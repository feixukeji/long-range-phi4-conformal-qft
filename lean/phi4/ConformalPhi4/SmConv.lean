/-
光滑场的卷积 `(ρ * h)(x) = ∫ ρ(z) h(x - z) dz`，`ρ`、`h` 光滑且 `ρ` 紧支：仍光滑，导数可以落在任一个因子上。
-/
import ConformalPhi4.SmDeriv
import Mathlib.Analysis.Calculus.ContDiff.Convolution

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal Convolution

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

/-- 紧支。 -/
def Cs (φ : Sm) : Prop := HasCompactSupport (φ : E3 → ℝ)

lemma sm_loc (h : Sm) : LocallyIntegrable (h : E3 → ℝ) (volume : Measure E3) := (sm_cont h).locallyIntegrable

lemma sm1 (h : Sm) : ContDiff ℝ 1 (h : E3 → ℝ) := (sm h).of_le (by simp)

/-- 卷积。`ρ` 不紧支时取零。 -/
noncomputable def cvl (ρ h : Sm) : Sm :=
  open Classical in if hρ : Cs ρ then
    ⟨(ρ : E3 → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (h : E3 → ℝ),
      hρ.contDiff_convolution_left (n := (⊤ : ℕ∞)) _ (sm ρ) (sm_loc h)⟩ else 0

variable {ρ h : Sm}

lemma cvl_apply (hρ : Cs ρ) (x : E3) : (cvl ρ h : E3 → ℝ) x = ∫ z, (ρ : E3 → ℝ) z * (h : E3 → ℝ) (x - z) := by
  rw [cvl, dif_pos hρ]; rfl

lemma cvl_int (hρ : Cs ρ) (x : E3) : Integrable (fun z => (ρ : E3 → ℝ) z * (h : E3 → ℝ) (x - z)) (volume : Measure E3) := by
  refine Continuous.integrable_of_hasCompactSupport ((sm_cont ρ).mul ((sm_cont h).comp (continuous_const.sub continuous_id))) ?_
  exact HasCompactSupport.mul_right hρ

lemma cvl_apply' (hρ : Cs ρ) (x : E3) : (cvl ρ h : E3 → ℝ) x = ∫ z, (ρ : E3 → ℝ) (x - z) * (h : E3 → ℝ) z := by
  rw [cvl_apply hρ, ← integral_sub_left_eq_self _ _ x]
  simp only [sub_sub_cancel]

lemma fd_ev (f : E3 → ℝ) (x : E3) (v : E3) : fderiv ℝ f x v = ∑ ν, v ν * fderiv ℝ f x (ev ν) := by
  have : v = ∑ ν : Fin 3, v ν • ev ν := by
    funext k; simp [ev, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  rw [map_sum]; exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, smul_eq_mul]

lemma pd_cvl_left (hρ : Cs ρ) (ν : Fin 3) : pd ν (cvl ρ h) = cvl (pd ν ρ) h := by
  ext x
  rw [pd_apply, cvl_apply (pd_cpt hρ ν)]
  have h1 := hρ.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) (sm1 ρ) (sm_loc h) x
  have h2 : (cvl ρ h : E3 → ℝ) = (ρ : E3 → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (h : E3 → ℝ) := by
    rw [cvl, dif_pos hρ]
  rw [h2, h1.fderiv, convolution_def]
  have h3 : ConvolutionExistsAt (fderiv ℝ (ρ : E3 → ℝ)) (h : E3 → ℝ) x ((ContinuousLinearMap.mul ℝ ℝ).precompL E3) volume :=
    (hρ.fderiv (𝕜 := ℝ)).convolutionExists_left _ ((sm1 ρ).continuous_fderiv one_ne_zero) (sm_loc h) x
  rw [ContinuousLinearMap.integral_apply h3]
  rfl

/-- 在积分号下求导。 -/
lemma conv_diff {f g : E3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hg : ContDiff ℝ 1 g) (x : E3) :
    HasFDerivAt (fun x => ∫ z, f z * g (x - z)) (∫ z, f z • fderiv ℝ g (x - z)) x := by
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hc.isCompact.neg.add (isCompact_closedBall x 1)).exists_bound_of_continuousOn hg'.continuousOn
  have hF : ∀ z y, HasFDerivAt (fun y => f z * g (y - z)) (f z • fderiv ℝ g (y - z)) y := fun z y => by
    have h1 : HasFDerivAt (fun y => y - z) (ContinuousLinearMap.id ℝ E3) y := (hasFDerivAt_id y).sub_const z
    have h2 := (((hg.differentiable one_ne_zero) (y - z)).hasFDerivAt.comp y h1).const_mul (f z)
    rwa [ContinuousLinearMap.comp_id] at h2
  have hi : ∀ y, Continuous fun z => f z * g (y - z) := fun y => hf.mul (hg.continuous.comp (continuous_const.sub continuous_id))
  have hc' : Continuous fun z => f z • fderiv ℝ g (x - z) := hf.smul (hg'.comp (continuous_const.sub continuous_id))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure E3)) (𝕜 := ℝ) (x₀ := x)
    (bound := fun z => |f z| * C) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) ((hi x).integrable_of_hasCompactSupport hc.mul_right) hc'.aestronglyMeasurable
    (ae_of_all _ fun z y hy => ?_) ((hf.integrable_of_hasCompactSupport hc).abs.mul_const C) (ae_of_all _ fun z y _ => hF z y)
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hz : f z = 0
  · rw [hz, abs_zero, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left (hC _ (Set.mem_add.2 ⟨-z, Set.neg_mem_neg.2 (subset_tsupport _ hz), y, Metric.ball_subset_closedBall hy, ?_⟩)) (abs_nonneg _)
    abel

lemma conv_fd {f g : E3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hg : ContDiff ℝ 1 g) (x v : E3) :
    fderiv ℝ (fun x => ∫ z, f z * g (x - z)) x v = ∫ z, f z * fderiv ℝ g (x - z) v := by
  have h1 : Continuous fun z => f z • fderiv ℝ g (x - z) :=
    hf.smul ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
  have h2 : HasCompactSupport fun z => f z • fderiv ℝ g (x - z) := hc.smul_right
  rw [(conv_diff hf hc hg x).fderiv, ContinuousLinearMap.integral_apply (h1.integrable_of_hasCompactSupport h2)]
  exact integral_congr_ae (ae_of_all _ fun z => rfl)

lemma pd_cvl_right (hρ : Cs ρ) (ν : Fin 3) : pd ν (cvl ρ h) = cvl ρ (pd ν h) := by
  refine Subtype.ext (funext fun x => ?_)
  have h0 : (cvl ρ h : E3 → ℝ) = fun x => ∫ z, (ρ : E3 → ℝ) z * (h : E3 → ℝ) (x - z) := funext fun x => cvl_apply hρ x
  have h1 := conv_fd (sm_cont ρ) hρ (sm1 h) x (Pi.single ν 1)
  rw [pd_apply, h0, h1, cvl_apply hρ]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [pd_apply])

lemma pw_cvl_left (hρ : Cs ρ) (l : List (Fin 3)) : pw l (cvl ρ h) = cvl (pw l ρ) h := by
  induction l with
  | nil => rfl
  | cons ν l ih => rw [pw_cons, ih, pd_cvl_left (pw_cpt hρ l), pw_cons]

lemma pw_cvl_right (hρ : Cs ρ) (l : List (Fin 3)) : pw l (cvl ρ h) = cvl ρ (pw l h) := by
  induction l with
  | nil => rfl
  | cons ν l ih => rw [pw_cons, ih, pd_cvl_right hρ, pw_cons]

/-- `|ρ * h| ≤ ‖ρ‖₁ sup |h|`，只需要 `h` 在 `x - supp ρ` 上的界。 -/
lemma cvl_bd (hρ : Cs ρ) {x : E3} {B : ℝ} (hB : ∀ z, (ρ : E3 → ℝ) z ≠ 0 → |(h : E3 → ℝ) (x - z)| ≤ B) :
    |(cvl ρ h : E3 → ℝ) x| ≤ (∫ z, |(ρ : E3 → ℝ) z|) * B := by
  rw [cvl_apply hρ, ← integral_mul_const]
  refine (norm_integral_le_integral_norm (fun z => (ρ : E3 → ℝ) z * (h : E3 → ℝ) (x - z))).trans ?_
  refine integral_mono (cvl_int hρ x).norm (((sm_cont ρ).integrable_of_hasCompactSupport hρ).abs.mul_const B) fun z => ?_
  show ‖(ρ : E3 → ℝ) z * (h : E3 → ℝ) (x - z)‖ ≤ |(ρ : E3 → ℝ) z| * B
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hz : (ρ : E3 → ℝ) z = 0
  · rw [hz, abs_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hB z hz) (abs_nonneg _)

/-- `|ρ * h| ≤ sup |ρ| ‖h‖₁`。 -/
lemma cvl_bd' (hρ : Cs ρ) (hh : Cs h) {x : E3} {B : ℝ} (hB : ∀ z, |(ρ : E3 → ℝ) z| ≤ B) :
    |(cvl ρ h : E3 → ℝ) x| ≤ B * ∫ z, |(h : E3 → ℝ) z| := by
  rw [cvl_apply' hρ, ← integral_const_mul]
  refine (norm_integral_le_integral_norm (fun z => (ρ : E3 → ℝ) (x - z) * (h : E3 → ℝ) z)).trans ?_
  have hi : Integrable (fun z => |(h : E3 → ℝ) z|) (volume : Measure E3) := ((sm_cont h).integrable_of_hasCompactSupport hh).abs
  refine integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _) (hi.const_mul B) (ae_of_all _ fun z => ?_)
  show ‖(ρ : E3 → ℝ) (x - z) * (h : E3 → ℝ) z‖ ≤ B * |(h : E3 → ℝ) z|
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)

end FC

end Flow

end ConformalPhi4
