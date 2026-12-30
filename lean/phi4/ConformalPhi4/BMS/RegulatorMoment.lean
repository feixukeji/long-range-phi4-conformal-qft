import ConformalPhi4.BMS.GaussianIntegral
import ConformalPhi4.BMSFieldMeasurable

/-! 附录 A，逐分量指数矩与联合能量。各阶导数分别使用 Schur 界，
在有限个分量之间只用凸性，不要求独立性。 -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.GaussianSquare
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 900000

variable {σ L i : ℕ} {hσ : 2 ≤ σ} {K ε : ℝ} {X : Finset Blk}
  {D : CovarianceData K σ L ε}

private lemma gamma_compact (D : CovarianceData K σ L ε) :
    HasCompactSupport (D.Γ : E3 → ℝ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:E3) L) fun x hx => D.support x ?_
  have hx' : (L:ℝ) < ‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  exact hx'.le.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
    PiLp.norm_apply_le (WithLp.toLp 2 x : R3) j)

private lemma component (M : FluctuationLaw D) (hX : ∀ x ∈ X, x.lev = i)
    (u : MultiIndex) {a B : ℝ} (ha : 0 ≤ a)
    (hs : a * (B + 1) ≤ 1 / 8)
    (hi : (∫ y : E3, |(pa (u+u) D.Γ : E3 → ℝ) y|) ≤ B)
    (h₀ : |(pa (u+u) D.Γ : E3 → ℝ) 0| ≤ B) :
    let F := fun ζ => Real.exp (a * ∑ x ∈ X, qI x (pa u) ζ)
    Integrable F M.P ∧ (∫ ζ, F ζ ∂M.P) ≤ 2 ^ X.card := by
  intro F
  have := M.probability
  let G := (-1:ℝ)^order u • pa (u+u) D.Γ
  have hg : HasCompactSupport (G : E3 → ℝ) := by
    unfold G
    rw [pa_wd]
    refine (pw_cpt (gamma_compact D) (wd (u+u))).mono fun x hx hz => hx ?_
    change (-1:ℝ)^order u * _ = 0
    rw [hz,mul_zero]
  have hG (y : E3) : |(G : E3 → ℝ) y| = |(pa (u+u) D.Γ : E3 → ℝ) y| := by
    change |(-1:ℝ)^order u * _| = _
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have hv : volume (blockRegion X) = X.card := by
    rw [blockRegion,measure_biUnion_finset (FSp.cb_disj hX) (fun x _ => cb_meas x)]
    simp [cb_vol]
  have hvr : volume.real (blockRegion X) = X.card := by simp [measureReal_def,hv]
  have : IsFiniteMeasure (volume.restrict (blockRegion X)) :=
    ⟨by rw [Measure.restrict_apply_univ,hv]; finiteness⟩
  have hc : IsCompact (⋃ x : X, cube x.val.pos) := isCompact_iUnion fun x => cube_compact _
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  have hU : ∀ᵐ y ∂(volume.restrict (blockRegion X)), ‖y‖ ≤ max 0 R := by
    have hm : MeasurableSet (blockRegion X) := X.measurableSet_biUnion fun x _ => cb_meas _
    filter_upwards [ae_restrict_mem hm] with y hy
    obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp hy
    exact (hR y (Set.mem_iUnion.mpr ⟨⟨x,hx⟩,cb_sub_cube hy⟩)).trans (le_max_right _ _)
  have hb : a * ((∫ y, |(G : E3 → ℝ) y|) + 1) ≤ 1/4 := by
    simp_rw [hG]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left hi _) ha).trans (by linarith)
  have H := integral_bound (stationary_pa M u) (pa_meas u) hg (le_max_left _ _) hU ha hb
  have eq (ζ : Sm) : (∫ y in blockRegion X, (pa u ζ : E3 → ℝ) y ^ 2) =
      ∑ x ∈ X, qI x (pa u) ζ :=
    integral_biUnion_finset X (fun x _ => cb_meas x) (FSp.cb_disj hX) (fun x _ => sq_int _ _)
  simp_rw [eq,hvr] at H
  have hf : Measurable F := ((Finset.measurable_sum X fun x _ =>
    qI_meas x (pa_meas u)).const_mul a).exp
  have hp (ζ) : 0 ≤ F ζ := (Real.exp_pos _).le
  have hI : Integrable F M.P := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr (H.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,?_⟩
  have hle : (G : E3 → ℝ) 0 ≤ B := (le_abs_self _).trans ((hG 0).trans_le h₀)
  have hlog : 4 * (a * (G : E3 → ℝ) 0) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith [mul_le_mul_of_nonneg_left hle ha]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hp)] at H
  refine ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp H).trans ?_
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  change 4 * (a * (X.card * (G : E3 → ℝ) 0)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg X.card : (0:ℝ) ≤ X.card)]

private lemma component_all (M : FluctuationLaw D) (hX : ∀ x ∈ X, x.lev = i)
    (hL : 1 ≤ L) (he : 0 < ε) (hk : 0 < K) {a : ℝ} (ha : 0 ≤ a)
    (hs : a * (K+1) ≤ 1/8) (u : MultiIndex) (hu : u ∈ mi σ) :
    let b := if u = 0 then a * (L:ℝ) ^ (-(3+ε)/2) else a
    let F := fun ζ => Real.exp (b * ∑ x ∈ X, qI x (pa u) ζ)
    Integrable F M.P ∧ (∫ ζ, F ζ ∂M.P) ≤ 2 ^ X.card := by
  dsimp only
  by_cases hz : u = 0
  · subst u
    rw [if_pos rfl]
    have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
    have hl' := zero_lt_one.trans_le hl
    let b := (L:ℝ)^((3+ε)/2)
    have h1 : 1 ≤ b := Real.one_le_rpow hl (by positivity)
    have h2 := zero_lt_one.trans_le h1
    have h3 : (L:ℝ) ^ (-(3+ε)/2) = b⁻¹ := by rw [neg_div,Real.rpow_neg hl'.le]
    rw [h3]
    refine component M hX 0 (B := K*b) (by positivity) ?_ ?_ ?_
    · calc
        _ ≤ a*b⁻¹ * (K*b+b) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = a*(K+1) := by field_simp
        _ ≤ _ := hs
    · simpa only [zero_add,pa_zero] using D.gammaL1
    · have hn : 0 ≤ (D.Γ : E3 → ℝ) 0 :=
        (abs_nonneg _).trans (M.kernel_bound 0 0)
      simp only [zero_add,pa_zero,abs_of_nonneg hn]
      exact D.gammaOrigin.trans (le_mul_of_one_le_right hk.le h1)
  · rw [if_neg hz]
    have hu' : u ∈ (mi σ).filter (· ≠ 0) := mem_filter.mpr ⟨hu,hz⟩
    refine component M hX u ha hs ?_ ?_
    · refine le_trans ?_ D.derivativeL1
      exact (single_le_sum (f := fun v => ∫ y, |(pa (u+v) D.Γ : E3 → ℝ) y|)
        (fun _ _ => integral_nonneg fun _ => abs_nonneg _) hu').trans
        (single_le_sum (f := fun v => ∑ w ∈ (mi σ).filter (· ≠ 0),
          ∫ y, |(pa (v+w) D.Γ : E3 → ℝ) y|) (fun _ _ => sum_nonneg fun _ _ =>
          integral_nonneg fun _ => abs_nonneg _) hu')
    · exact (single_le_sum (fun _ _ => abs_nonneg _) hu').trans D.derivativeOrigin

private lemma exp_sum {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    Real.exp (∑ i ∈ s, f i) ≤ (∑ i ∈ s, Real.exp (s.card * f i)) / s.card := by
  let y := ∑ i ∈ s, f i
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  rw [le_div_iff₀ hp]
  have ht (i : ι) : Real.exp y * (s.card * f i - y + 1) ≤ Real.exp (s.card * f i) := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos y).le).trans_eq ?_
    rw [← Real.exp_add,add_sub_cancel]
  calc
    _ = ∑ i ∈ s, Real.exp y * (s.card * f i - y + 1) := by
      rw [← mul_sum,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,
        nsmul_eq_mul]
      unfold y
      ring
    _ ≤ _ := sum_le_sum fun i _ => ht i

def budget (K : ℝ) (σ : ℕ) := (24 * (mi σ).card * (K+1))⁻¹

lemma mi_nonempty (σ : ℕ) : (mi σ).Nonempty := ⟨0,(zeroIndex σ).property⟩

lemma budget_pos (hk : 0 < K) (σ : ℕ) : 0 < budget K σ := by
  have := card_pos.mpr (mi_nonempty σ)
  unfold budget
  positivity

theorem energy_moment (M : FluctuationLaw D) (hX : ∀ x ∈ X, x.lev = i)
    (hL : 1 ≤ L) (he : 0 < ε) (hk : 0 < K) {κ : ℝ} (hk₀ : 0 < κ)
    (hk₁ : κ ≤ budget K σ) :
    let f := fun ζ => fluctReg (3*κ) (fluctuationStrength L ε (3*κ))
      (restrictSmooth σ hσ X ζ)
    Integrable f M.P ∧ (∫ ζ, f ζ ∂M.P) ≤ 2 ^ X.card := by
  intro f
  let N := ((mi σ).card : ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (card_pos.mpr (mi_nonempty σ))
  have hs : N * (3*κ) * (K+1) ≤ 1/8 := by
    have h : κ ≤ (24*N*(K+1))⁻¹ := hk₁
    rw [← one_div,le_div_iff₀ (by positivity)] at h
    linarith
  let F (u : MultiIndex) (ζ : Sm) :=
    (if u = 0 then fluctuationStrength L ε (3*κ) else 3*κ) * ∑ x ∈ X, qI x (pa u) ζ
  let E (u : MultiIndex) (ζ : Sm) := Real.exp (N * F u ζ)
  have hE (u) (hu : u ∈ mi σ) : Integrable (E u) M.P ∧ (∫ ζ, E u ζ ∂M.P) ≤ 2 ^ X.card := by
    have H := component_all M hX hL he hk (by positivity) hs u hu
    simpa only [E,F,fluctuationStrength,← mul_assoc,mul_ite] using H
  have eq (ζ : Sm) : f ζ = Real.exp (∑ u ∈ mi σ, F u ζ) := by
    unfold f fluctReg largeReg gradientEnergy
    rw [massEnergy_restrictSmooth,← Real.exp_add]
    simp only [restrictSmooth,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,smoothL2_norm_sq]
    rw [sum_comm,sum_coe_sort (mi σ) (fun u => ∑ x : X,
      if u = 0 then 0 else qI x.val LinearMap.id (pa u ζ))]
    have hz : (0 : MultiIndex) ∈ mi σ := (zeroIndex σ).property
    let t u := ∑ x : X, if u = 0 then 0 else qI x.val LinearMap.id (pa u ζ)
    let m := fluctuationStrength L ε (3*κ) * ∑ x ∈ X, qI x LinearMap.id ζ
    have H (u : MultiIndex) : F u ζ = 3*κ * t u + (if u = 0 then m else 0) := by
      by_cases hu : u = 0
      · subst u
        simp only [F,t,m,if_true,sum_const_zero,mul_zero,zero_add,qI,pa_zero,LinearMap.id_apply]
      · simp only [F,t,if_neg hu,add_zero]
        rw [sum_coe_sort X (fun x => qI x LinearMap.id (pa u ζ))]
        rfl
    simp_rw [H]
    rw [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos hz]
  have hm : Measurable f := by
    rw [funext eq]
    exact (Finset.measurable_sum _ fun u _ =>
      (Finset.measurable_sum _ fun x _ => qI_meas x (pa_meas u)).const_mul _).exp
  have hi := integrable_finsetSum (mi σ) (fun u hu => (hE u hu).1)
  have hle (ζ) : f ζ ≤ (∑ u ∈ mi σ, E u ζ)/N := (eq ζ).trans_le
    (exp_sum _ (mi_nonempty σ) (fun u => F u ζ))
  have hI : Integrable f M.P := (hi.div_const N).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ζ => by
      rw [Real.norm_of_nonneg (show 0 ≤ f ζ by rw [eq]; positivity)]
      exact hle ζ)
  refine ⟨hI,(integral_mono hI (hi.div_const N) hle).trans ?_⟩
  rw [integral_div,integral_finsetSum _ fun u hu => (hE u hu).1,div_le_iff₀ hn]
  refine (sum_le_sum fun u hu => (hE u hu).2).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

end
end ConformalPhi4.BMS.GaussianSquare
