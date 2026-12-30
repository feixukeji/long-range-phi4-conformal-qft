import ConformalPhi4.UV.Reference
import ConformalPhi4.UV.Centers
import ConformalPhi4.Region

/-! 在引入任意有符号磨光核之前固定白噪声核的形状和归一化。
所有定理 F 数据均由这个形状构造。 -/
open MeasureTheory Set Filter Topology
open scoped SchwartzMap ContDiff RealInnerProductSpace
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS CD
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

structure Shape (D : DCutoff) (t : ℝ → ℝ) : Prop where
  nonzero : ∃ x, D.g x ≠ 0
  radius : ∀ x, 1/4 ≤ ‖x‖ → D.g x = 0
  amplitude : ∃ lo > (0:ℝ), ∃ hi, ∀ ε ∈ Ioc (0:ℝ) (1/5),
    t ε ∈ Icc lo hi ∧ ∃ ht : 0 < t ε, Normalized (bump D (t ε) ht) (scalingDimension ε)

theorem exists_shape : ∃ D t, Shape D t := by
  obtain ⟨D,t,hn,hr,ha⟩ := normalized_shape
  exact ⟨D,t,hn,hr,ha⟩

variable {D : DCutoff} {t : ℝ → ℝ} {ρ : Mollifier R3}

theorem Shape.shell (h : Shape D t) :
    ∃ K, Cov141.UOk (Cov141.cv volume (D.bump : E3 → ℝ)) K := by
  have hs (x : E3) (hx : 1/2 ≤ ‖x‖) :
      Cov141.cv volume (D.bump : E3 → ℝ) x = 0 := by
    unfold Cov141.cv
    apply integral_eq_zero_of_ae
    filter_upwards with y
    have hh (z : E3) (hz : 1/4 ≤ ‖z‖) : (D.bump : E3 → ℝ) z = 0 :=
      h.radius _ (hz.trans (toLp_ge z))
    by_cases hy : 1/4 ≤ ‖y‖
    · rw [hh _ hy,zero_mul]; rfl
    · rw [hh (x-y) (by linarith [norm_sub_norm_le x y]),mul_zero]; rfl
  have hc : HasCompactSupport (Cov141.cv volume (D.bump : E3 → ℝ)) :=
    HasCompactSupport.intro (isCompact_closedBall 0 (1/2)) fun x hx =>
      hs x (by rw [mem_closedBall_zero_iff,not_le] at hx; exact hx.le)
  have eq (x : E3) : Cov141.cv volume (D.bump : E3 → ℝ) x = D.u (euclid x) := by
    rw [← D.shell_eq,DCutoff.shell,cvl_apply D.bump_compact]; rfl
  have hu : ContDiff ℝ ∞ (Cov141.cv volume (D.bump : E3 → ℝ)) :=
    D.bump_compact.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (sm D.bump) (sm_cont D.bump).locallyIntegrable
  refine (Cov141.uOk_of_smooth (hu.of_le (WithTop.coe_le_coe.mpr
    (show (4:ℕ∞) ≤ ⊤ from le_top))) hc (fun x => ?_) hs).imp fun _ h => h.2
  rw [eq,eq,map_neg]
  exact D.u_invariant (LinearIsometryEquiv.neg ℝ) _

def Coherent (D : DCutoff) (t : ℝ → ℝ) (N : NoiseBasis ρ) :=
  N.G = D.bump ∧ ∀ ε ∈ Ioc (0:ℝ) (1/5), ∃ d, N.Model ε d ∧ d.g = t ε • D.bump

theorem Shape.noise (h : Shape D t) (ρ : Mollifier R3) :
    ∃ N : NoiseBasis ρ, Coherent D t N ∧ ∀ ε ∈ Ioc (0:ℝ) (1/5), ∀ ht : 0 < t ε,
      ∀ (L e : ℝ), 1 ≤ L → 0 ≤ e → e ≤ 1 → e * Real.log L ≤ 1 →
      Real.log L / N.Kr ≤ (bump D (t ε) ht).refA L e ∧
      (bump D (t ε) ht).refA L e ≤ N.Kr * Real.log L := by
  obtain ⟨lo,hlo,hi,ht⟩ := h.amplitude
  have hhi : 0 < hi :=
    let q := (ht (1/5) ⟨by norm_num,le_rfl⟩).1
    (hlo.trans_le q.1).trans_le q.2
  obtain ⟨ℓ,hℓ,_,hρs⟩ := ρ.exists_small_support
  let r : Sm := ⟨(ρ.scaled hℓ).toFun ∘ euclid, (ρ.scaled hℓ).smooth.comp euclid.contDiff⟩
  have hrs (x : E3) (hx : 1/16 < ‖x‖) : (r : E3 → ℝ) x = 0 :=
    hρs _ (hx.trans_le (toLp_ge x))
  have hrc : Cs r := HasCompactSupport.intro (isCompact_closedBall 0 (1/16))
    fun x hx => hrs x (by rwa [mem_closedBall_zero_iff,not_le] at hx)
  have hgs (x : E3) (hx : 1/4 < ‖x‖) : (D.bump : E3 → ℝ) x = 0 :=
    h.radius _ (hx.le.trans (toLp_ge x))
  have hge (x : E3) : (D.bump : E3 → ℝ) (-x) = (D.bump : E3 → ℝ) x :=
    D.even_g (euclid x)
  have hgn (x : E3) : 0 ≤ (D.bump : E3 → ℝ) x := D.nonneg _
  have hg1 : 0 < ∫ x, (D.bump : E3 → ℝ) x := by rw [← int_R3]; exact positive_mass h.nonzero
  obtain ⟨K,hK⟩ := h.shell
  obtain ⟨Kr,hKr,href⟩ := exists_cv_referenceA_uniform D.bump D.bump_compact hgs hge hgn hg1
    (hi := hi) hlo
  obtain ⟨K₁,h₁,hcov⟩ := exists_covarianceData_uniform 6 r D.bump hrc D.bump_compact hi hhi.le
  let N : NoiseBasis ρ := ⟨ℓ,K₁,Kr,r,D.bump,lo,hi,K,hℓ,h₁,hKr,hrc,D.bump_compact,
    hlo,(ht (1/5) ⟨by norm_num,le_rfl⟩).1.1.trans (ht (1/5) ⟨by norm_num,le_rfl⟩).1.2,hg1,hK⟩
  refine ⟨N,⟨rfl,fun ε hε => ?_⟩,?_⟩
  swap
  · intro ε hε hp L e hL he he' heL
    have hs : ((bump D (t ε) hp).shell : E3 → ℝ) =
        Cov141.cv volume ((t ε • D.bump : Sm) : E3 → ℝ) := by
      funext x
      rw [DCutoff.shell,cvl_apply (bump D (t ε) hp).bump_compact]
      rfl
    rw [DCutoff.refA,hs]
    exact href _ (ht ε hε).1 L e hL he he' heL
  obtain ⟨h₀,hp,G,hG,hN⟩ := ht ε hε
  have hd : scalingDimension ε ∈ Icc (7/10:ℝ) (3/4) := by
    unfold scalingDimension; constructor <;> linarith [hε.1,hε.2]
  let d : CD := {
    ρ := r
    g := t ε • D.bump
    Δ := scalingDimension ε
    ρs := hrs
    gs := fun x hx => by change t ε * (D.bump : E3 → ℝ) x = 0; rw [hgs x hx,mul_zero]
    ρe := fun x => (ρ.scaled hℓ).invariant (LinearIsometryEquiv.neg ℝ) (euclid x)
    ge := fun x => congrArg (t ε * ·) (hge x)
    ρ1 := by rw [← int_R3]; exact (ρ.scaled hℓ).integral_eq_one
    g0 := fun x => mul_nonneg hp.le (hgn x)
    g1 := by
      change 0 < ∫ x, t ε * (D.bump : E3 → ℝ) x
      rw [integral_const_mul]
      exact mul_pos hp hg1
    hΔ := by linarith [hd.1]
    hΔ' := by linarith [hd.2] }
  have hm : RhoOf d ρ ℓ := fun _ => rfl
  have hr : Rad (d.g : E3 → ℝ) := by
    intro x y hxy
    have hn : ‖euclid x‖ = ‖euclid y‖ := by rw [← eu_ofLp,← eu_ofLp]; exact hxy
    let A : R3 ≃ₗᵢ[ℝ] R3 := (ℝ ∙ (euclid x - euclid y))ᗮ.reflection
    have e : A (euclid x) = euclid y := Submodule.reflection_sub hn
    exact congrArg (t ε * ·) ((D.radial A (euclid x)).symm.trans (congrArg D.g e))
  refine ⟨d,⟨rfl,rfl,⟨t ε,h₀,rfl⟩,hm,?_,hr,?_,fun L hL hlog =>
    href (t ε) h₀ L ε hL hε.1.le (hε.2.trans (by norm_num)) hlog,
    fun P L ho hl => hcov d P ρ ℓ (t ε) ε L ho hl hm hr rfl rfl hp.le h₀.2 hd.1 rfl hd.2⟩,rfl⟩
  · have he : sch d.g d.gc = G := by ext x; exact hG x
    change noiseWeight (sch d.g d.gc) axis (3-2*scalingDimension ε) = 1
    rw [he,hN]
  · rw [CD.n1,← int_R3]; exact ρ.scaled_abs_integral hℓ

theorem center_eq {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ} (S : Stage P ε)
    (ht : 0 < t ε) (hg : S.D.g = t ε • D.bump) :
    S.gbar = (bump D (t ε) ht).center P.L ε := by
  let D' := bump D (t ε) ht
  have hs : D'.shell = cvl S.D.g S.D.g := by
    rw [hg]; rfl
  have he : (D'.shell : E3 → ℝ) = Cov141.cv volume (S.D.g : E3 → ℝ) :=
    funext fun x => by rw [hs,cvl_apply S.D.gc]; rfl
  unfold Stage.gbar NoiseBasis.gbar refCoef DCutoff.center DCutoff.refA
  rw [S.M.delta,show 2*scalingDimension ε = (3-ε)/2 by unfold scalingDimension; ring,← he]

end
end ConformalPhi4.Flow.FC.UV
