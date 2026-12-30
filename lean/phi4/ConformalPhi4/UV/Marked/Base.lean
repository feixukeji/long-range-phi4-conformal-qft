import ConformalPhi4.UV.Marked.Window
import ConformalPhi4.UV.Marked.Joint

/-! 将任意固定 m 融入检验。这样只需比较 m=0 时
两个末层的移位单位，不涉及任何有源传播的连续性。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Abstract (scale scale_apply)
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {A : D.Dynamics P e} {J : O.S.rg.Shell} {g μ : ℝ}
  {f : Test} {n m j q : ℕ} {ν : UV.Law} {t : ℝ → ℝ}

def BaseComparison (H : Ready W w e) (O : Orbit P e) (D : DCutoff) (g μ : ℝ) :=
  ∀ f : Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ᶠ q : ℕ in atTop, ∀ π, D.IsCut (scalingDimension e) g μ P.L n 0 q π →
      ∀ᶠ j in atTop, |shortValue H O n 0 j f - Abstract.lap π f| ≤ δ

lemma shrink_test (P : Plan N) (e : ℝ) (m : ℕ) (hf : HasCompactSupport f) :
    ∃ k : Test, HasCompactSupport k ∧ ∀ n,
      source P.L (scalingDimension e) n f = source P.L (scalingDimension e) (n+m) k := by
  let t := Real.log ((P.L:ℝ)^m)⁻¹
  have hp := pow_pos (zero_lt_one.trans P.L1) m
  refine ⟨scale (scalingDimension e) t f,scale_cs _ _ hf,fun n => ?_⟩
  apply Subtype.ext
  rw [source_eq,source_eq,fU_scale (inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) _)),
    show Real.exp t = _ from Real.exp_log (inv_pos.mpr hp),
    pow_add,mul_inv,mul_div_cancel_right₀ _ (inv_ne_zero hp.ne')]

lemma zero_cut {k : Test} {π π' : UV.Law} (hg : 0 < g)
    (hf : HasCompactSupport f) (hk : HasCompactSupport k)
    (he : source P.L (scalingDimension e) n f = source P.L (scalingDimension e) (n+m) k)
    (hu : D.IsCut (scalingDimension e) g μ P.L n m q π)
    (hu' : D.IsCut (scalingDimension e) g μ P.L (n+m) 0 q π') :
    Abstract.lap π f = Abstract.lap π' k := by
  obtain ⟨γ,hγ⟩ := D.exists_gaussian (scalingDimension e) P.odd.pos (n+m) q
  have hb (r : ℕ) (p : Test) : Volume.bareSource ((P.L:ℝ)^r) (scalingDimension e) p =
      (source P.L (scalingDimension e) r p : E3 → ℝ) := by
    funext x; simp only [Volume.bareSource,Volume.nextSource,Function.comp_apply,source_eq,fU]; rfl
  rw [Abstract.lap,Abstract.lap,(Volume.cut_laplace P.odd.pos hg hu hγ hf).2,
    (Volume.cut_laplace P.odd.pos hg hu' hγ hk).2,hb,hb,he,Nat.add_zero]

theorem BaseComparison.fixed (h : BaseComparison H O D g μ) (hg : 0 < g)
    (hf : HasCompactSupport f) (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ q in atTop, ∀ π, D.IsCut (scalingDimension e) g μ P.L n m q π →
      ∀ᶠ j in atTop, |shortValue H O n m j f - Abstract.lap π f| ≤ δ := by
  obtain ⟨k,hk,he⟩ := shrink_test P e m hf
  filter_upwards [(tendsto_add_atTop_nat m).eventually (h k hk δ hd)] with n hn
  filter_upwards [hn] with q hq π hπ
  obtain ⟨π',hπ'⟩ := D.exists_cut (scalingDimension e) P.odd.pos hg μ (n+m) 0 q
  rw [zero_cut (P := P) hg hf hk (he n) hπ hπ']
  filter_upwards [hq π' hπ'] with j hj
  rw [shortValue,prefix_congr H O (he n)]
  exact hj

theorem BaseComparison.compare (h : BaseComparison H O D g μ)
    (hg : 0 < g) (hj : ReferenceShell O D J) (hd : O.S.D.g = D.bump)
    (hh : Fluct O) (hu : TorusJoint D P.L e g μ ν) : Compare H O D g μ := by
  intro f hf δ hδ
  have he : 0 < δ/4 := by positivity
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hu f hf _ he)
  obtain ⟨m,hm,hm'⟩ := ((window_value H hj hd hh hf he).and
    (eventually_ge_atTop a.2)).exists
  filter_upwards [h.fixed hg hf m he,eventually_ge_atTop a.1,eventually_ge_atTop a.2,
    eventually_ge_atTop 1] with n hn hn₁ hn₂ hn₃
  obtain ⟨k,hk,hk'⟩ := (hn.and (ha (n,m) ⟨hn₁,hm'⟩)).exists
  obtain ⟨π,hπ⟩ := D.exists_cut (scalingDimension e) P.odd.pos hg μ n m k
  have h₁ : |Abstract.lap π f - Abstract.lap ν f| < δ/4 := hk' π hπ
  filter_upwards [ha (n,n) ⟨hn₁,hn₂⟩] with q hq π' hπ'
  have h₂ : |Abstract.lap π' f - Abstract.lap ν f| < δ/4 := hq π' hπ'
  filter_upwards [hm n hn₃,hk π hπ] with j hv hj
  have h₃ := (abs_sub_le _ _ _).trans (add_le_add hv hj)
  have h₄ := abs_sub_le (Abstract.lap π f) (Abstract.lap ν f) (Abstract.lap π' f)
  rw [abs_sub_comm _ (Abstract.lap ν f)] at h₂
  refine (abs_sub_le _ (Abstract.lap π f) _).trans ?_
  linarith only [h₁,h₂,h₃,h₄]

def LastScale (D : DCutoff) (t : ℝ → ℝ) (P : Plan N) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {W : Thresholds P} {w : Weights} (H : Ready W w ε)
    (O : Orbit P ε), O.S.D.g = t ε • D.bump → 0 < O.g → O.Ten →
    ∀ (ht : 0 < t ε) (B : (bump D (t ε) ht).Dynamics P ε) (m : ℝ),
      let g := (bump D (t ε) ht).center P.L ε
      B.Critical g m → Tracks O B g m → BaseComparison H O (bump D (t ε) ht) g m

theorem real_of_lastScale (H₉ : BMSEstimatesOrder 9) (hs : Shape D t) :
    ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P →
      LastScale D t P → RealEstimates D t P := by
  filter_upwards [reference_joint (N := N) H₉ hs,small_patch] with L hl hu P he hp h
  filter_upwards [hl P he hp,h,fluct_eventually hp] with ε hε hr hh
  intro W w H O hd hg hT ht B m g hc htr
  obtain ⟨ν,hν⟩ := hε ht B m hc
  have h₀ := hr H O hd hg hT ht B m hc htr
  obtain ⟨heq,_⟩ := htr
  have hj := reference_reindex ht hd B heq
  exact ⟨bounded H hj hd (hh O) (he.symm ▸ hu),h₀.compare B.S.pos hj hd (hh O) hν⟩

end
end ConformalPhi4.Flow.FC.UV.Marked
