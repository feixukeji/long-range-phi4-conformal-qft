/-
[1] 的截断测度存在，及其期望的公式。
-/
import ConformalPhi4.Smear

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped SchwartzMap NNReal ENNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open SchwartzSep FieldBorel WeakConv Smear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace CutMeas

/-- 尺度 `a` 的磨光核。 -/
noncomputable def r0 (ρ : Mollifier E) {a : ℝ} (ha : 0 < a) : 𝓢(E, ℝ) := (ρ.hasCompactSupport_shift ha 0).toSchwartzMap (ρ.contDiff_shift a 0)

variable (ρ : Mollifier E) {a : ℝ} (ha : 0 < a)

lemma shift_tr (x : E) : (ρ.hasCompactSupport_shift ha x).toSchwartzMap (ρ.contDiff_shift a x) = tr x (r0 ρ ha) := by
  ext y
  show ρ.shift a x y = ρ.shift a 0 (y - x)
  simp only [Mollifier.shift]; congr 3; abel

lemma smear_eq (φ : Field E) (x : E) : ρ.smear ha φ x = fv (r0 ρ ha) φ x := by
  unfold Mollifier.smear fv; rw [shift_tr]

lemma smear_cont (φ : Field E) : Continuous (ρ.smear ha φ) := (fv_cont (r0 ρ ha) φ).congr fun x => (smear_eq ρ ha φ x).symm

lemma smear_bd (φ : Field E) : ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, |ρ.smear ha φ x| ≤ C * (1 + ‖x‖) ^ m := by
  obtain ⟨m, C, h1, h2⟩ := fv_bd (r0 ρ ha) φ
  exact ⟨m, C, h1, fun x => by rw [smear_eq]; exact h2 x⟩

lemma smear_meas : Measurable (Function.uncurry (ρ.smear ha)) := by
  have : Function.uncurry (ρ.smear ha) = Function.uncurry (fv (r0 ρ ha)) := funext fun p => smear_eq ρ ha p.1 p.2
  rw [this]; exact fv_meas _

/-- `φ ↦ φ * ρ_a`，取值在 `𝒮'`。 -/
noncomputable def Tm (φ : Field E) : Field E := ofFun (ρ.smear ha φ) (smear_cont ρ ha φ) (smear_bd ρ ha φ)

lemma Tm_apply (φ : Field E) (f : 𝓢(E, ℝ)) : Tm ρ ha φ f = ∫ x, ρ.smear ha φ x * f x := rfl

lemma Tm_meas : Measurable (Tm ρ ha) := meas_Field fun f => by
  have h1 : StronglyMeasurable (Function.uncurry fun (φ : Field E) x => ρ.smear ha φ x * f x) := ((smear_meas ρ ha).mul (f.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  exact h1.integral_prod_right.measurable

/-- 四次多项式的下界。 -/
lemma pot_lo {g : ℝ} (hg : 0 < g) (m c t : ℝ) : -((|m| + 6 * g * |c|) ^ 2 / (4 * g) + 3 * g * c ^ 2 + |m| * |c|) ≤ g * wick4 c t + m * wick2 c t := by
  unfold wick4 wick2
  set B := |m| + 6 * g * |c| with hB
  have h1 : -(B * t ^ 2) ≤ (m - 6 * g * c) * t ^ 2 := by
    have h2 : |m - 6 * g * c| ≤ B := (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < 6 * g)])
    have h3 := (abs_le.1 h2).1
    nlinarith [sq_nonneg t]
  have h4 : -(B ^ 2 / (4 * g)) ≤ g * t ^ 4 - B * t ^ 2 := by
    have h5 : g * t ^ 4 - B * t ^ 2 + B ^ 2 / (4 * g) = g * (t ^ 2 - B / (2 * g)) ^ 2 := by field_simp; ring
    have : 0 ≤ g * (t ^ 2 - B / (2 * g)) ^ 2 := by positivity
    linarith
  have h6 : -(|m| * |c|) ≤ -(m * c) := by rw [← abs_mul]; exact neg_le_neg (le_abs_self _)
  have h7 : 0 ≤ g * c ^ 2 := by positivity
  nlinarith

variable (χ : IRCutoff E) {b : ℝ} (hb : 0 < b)

include hb in
lemma χ_cs : HasCompactSupport fun x : E => χ.toFun (b⁻¹ • x) := χ.compact.comp_homeomorph (Homeomorph.smulOfNeZero b⁻¹ (inv_ne_zero hb.ne'))

lemma χ_cont : Continuous fun x : E => χ.toFun (b⁻¹ • x) := χ.smooth.continuous.comp (continuous_const_smul _)

include hb in
lemma χ_int : Integrable fun x : E => χ.toFun (b⁻¹ • x) := (χ_cont χ).integrable_of_hasCompactSupport (χ_cs χ hb)

variable (Δ : ℝ)

/-- 相互作用的被积函数。 -/
noncomputable def dens (b g m : ℝ) (φ : Field E) (x : E) : ℝ :=
  χ.toFun (b⁻¹ • x) * (g * wick4 (ρ.wickConst Δ ha) (ρ.smear ha φ x) + m * wick2 (ρ.wickConst Δ ha) (ρ.smear ha φ x))

lemma action_eq (b g m : ℝ) (φ : Field E) : action Δ ρ χ ha b g m φ = ∫ x, dens ρ ha χ Δ b g m φ x := rfl

lemma dens_cont (b g m : ℝ) (φ : Field E) : Continuous (dens ρ ha χ Δ b g m φ) := by
  have h := smear_cont ρ ha φ
  have h2 := χ_cont χ (b := b)
  unfold dens wick4 wick2
  fun_prop

include hb in
lemma dens_int (g m : ℝ) (φ : Field E) : Integrable (dens ρ ha χ Δ b g m φ) :=
  (dens_cont ρ ha χ Δ b g m φ).integrable_of_hasCompactSupport ((χ_cs χ hb).mul_right)

lemma action_meas (b g m : ℝ) : Measurable (action Δ ρ χ ha b g m) := by
  have h1 : StronglyMeasurable (Function.uncurry fun (φ : Field E) x => dens ρ ha χ Δ b g m φ x) := by
    have h := smear_meas ρ ha
    have h2 : Measurable fun p : Field E × E => χ.toFun (b⁻¹ • p.2) := (χ_cont χ).measurable.comp measurable_snd
    unfold dens wick4 wick2 Function.uncurry
    have h3 : Measurable fun p : Field E × E => ρ.smear ha p.1 p.2 := h
    exact (h2.mul (((((h3.pow_const 4).sub ((h3.pow_const 2).const_mul _)).add_const _).const_mul _).add (((h3.pow_const 2).sub_const _).const_mul _))).stronglyMeasurable
  exact h1.integral_prod_right.measurable

include hb in
/-- 作用量有下界。 -/
lemma action_lo {g : ℝ} (hg : 0 < g) (m : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : Field E, -K ≤ action Δ ρ χ ha b g m φ := by
  set c := ρ.wickConst Δ ha
  set K₀ := (|m| + 6 * g * |c|) ^ 2 / (4 * g) + 3 * g * c ^ 2 + |m| * |c|
  have hK : 0 ≤ K₀ := by positivity
  refine ⟨(∫ x : E, χ.toFun (b⁻¹ • x)) * K₀, mul_nonneg (integral_nonneg fun x => χ.nonneg _) hK, fun φ => ?_⟩
  rw [action_eq, ← integral_mul_const, ← integral_neg]
  refine integral_mono ((χ_int χ hb).mul_const _).neg (dens_int ρ ha χ hb Δ g m φ) fun x => ?_
  have h1 := mul_le_mul_of_nonneg_left (pot_lo hg m c (ρ.smear ha φ x)) (χ.nonneg (b⁻¹ • x))
  show -(χ.toFun (b⁻¹ • x) * K₀) ≤ _
  rw [← mul_neg]; exact h1

include hb in
lemma exp_int {μ : Measure (Field E)} [IsFiniteMeasure μ] {g : ℝ} (hg : 0 < g) (m : ℝ) : Integrable (fun φ => Real.exp (-action Δ ρ χ ha b g m φ)) μ := by
  obtain ⟨K, -, hK⟩ := action_lo ρ ha χ hb Δ hg m
  refine Integrable.of_bound ((action_meas ρ ha χ Δ b g m).neg.exp).aestronglyMeasurable (Real.exp K) (ae_of_all _ fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (by linarith [hK φ])

include hb in
/-- **截断测度的存在。** -/
theorem exists_cutoff {μ : Measure (Field E)} {Δ : ℝ} (hμ : IsFractionalGaussian Δ μ) {g : ℝ} (hg : 0 < g) (m : ℝ) :
    IsCutoffMeasure Δ ρ χ ha b g m ((μ.tilted fun φ => -action Δ ρ χ ha b g m φ).map (Tm ρ ha)) := by
  have := hμ.1
  have h1 : IsProbabilityMeasure (μ.tilted fun φ => -action Δ ρ χ ha b g m φ) := isProbabilityMeasure_tilted (exp_int ρ ha χ hb Δ hg m)
  exact ⟨μ, Tm ρ ha, hμ, Tm_meas ρ ha, Tm_apply ρ ha, Measure.isProbabilityMeasure_map (Tm_meas ρ ha).aemeasurable, rfl⟩

end CutMeas

end ConformalPhi4
