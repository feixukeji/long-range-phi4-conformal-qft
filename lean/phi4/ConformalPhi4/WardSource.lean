import ConformalPhi4.UMom

/-! 引理 9.4。直接计算归一化高斯指数的 L² 差及偶部。 -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace ConformalPhi4.Flow.Source
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- 外源 t j，X=ζ(j)。 -/
def factor (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (t * X ω - Var[X;μ] * t^2 / 2)

def err (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) (ω : Ω) := factor μ X t ω - 1

def evenErr (μ : Measure Ω) (X : Ω → ℝ) (ω : Ω) := (err μ X 1 ω + err μ X (-1) ω) / 2

theorem factor_mul (μ : Measure Ω) (X : Ω → ℝ) (s t : ℝ) (ω : Ω) :
    factor μ X s ω * factor μ X t ω =
      Real.exp (Var[X;μ]*s*t) * factor μ X (s+t) ω := by
  unfold factor
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

variable (hX : HasGaussianLaw X μ) (hx : ∫ ω, X ω ∂μ = 0)
include hX hx

omit [IsProbabilityMeasure μ] in
theorem factor_mean (t : ℝ) :
    Integrable (factor μ X t) μ ∧ ∫ ω, factor μ X t ω ∂μ = 1 := by
  have he := hX.map_eq_gaussianReal
  rw [hx] at he
  have hi : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := Var[X;μ].toNNReal) t
    rw [← he] at h
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mp h
  have h := mgf_gaussianReal he t
  rw [mgf, zero_mul, zero_add,Real.coe_toNNReal _ (variance_nonneg _ _)] at h
  unfold factor
  simp only [Real.exp_sub]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,h,div_self (Real.exp_pos _).ne']

theorem err_memLp (t : ℝ) : MemLp (err μ X t) 2 μ := by
  have h : MemLp (factor μ X t) 2 μ := by
    refine (memLp_two_iff_integrable_sq (factor_mean hX hx t).1.aestronglyMeasurable).mpr ?_
    simp only [pow_two, factor_mul]
    exact (factor_mean hX hx (t+t)).1.const_mul _
  exact h.sub (memLp_const (1:ℝ))

theorem err_product (s t : ℝ) :
    ∫ ω, err μ X s ω * err μ X t ω ∂μ = Real.exp (Var[X;μ]*s*t) - 1 := by
  have eq (ω) : err μ X s ω * err μ X t ω =
      Real.exp (Var[X;μ]*s*t) * factor μ X (s+t) ω - factor μ X s ω - factor μ X t ω + 1 := by
    rw [← factor_mul,err,err]; ring
  have h := (factor_mean hX hx (s+t)).1.const_mul (Real.exp (Var[X;μ]*s*t))
  have ha := (factor_mean hX hx s).1
  have hb := (factor_mean hX hx t).1
  simp_rw [eq]
  erw [integral_add ((h.sub ha).sub hb) (integrable_const _),integral_sub (h.sub ha) hb,
    integral_sub h ha, integral_const_mul, (factor_mean hX hx _).2,
    (factor_mean hX hx _).2,(factor_mean hX hx _).2]
  simp


theorem err_sq :
    ∫ ω, (err μ X 1 ω)^2 ∂μ = Real.exp (Var[X;μ]) - 1 := by
  simpa [pow_two] using err_product hX hx 1 1

theorem evenErr_sq :
    ∫ ω, (evenErr μ X ω)^2 ∂μ =
      (Real.exp (Var[X;μ]) - 1)^2 / (2 * Real.exp (Var[X;μ])) := by
  let a := err μ X 1
  let b := err μ X (-1)
  have ha : MemLp a 2 μ := err_memLp hX hx _
  have hb : MemLp b 2 μ := err_memLp hX hx _
  have eq (ω) : (evenErr μ X ω)^2 =
      (a ω * a ω + 2 * (a ω * b ω) + b ω * b ω) / 4 := by
    change ((a ω + b ω) / 2)^2 = _
    ring
  simp_rw [eq]
  erw [integral_div,integral_add ((ha.integrable_mul ha).add ((ha.integrable_mul hb).const_mul 2))
    (hb.integrable_mul hb),integral_add (ha.integrable_mul ha) ((ha.integrable_mul hb).const_mul 2),
    integral_const_mul]
  unfold a b
  simp only [Pi.mul_apply]
  rw [err_product hX hx,err_product hX hx,err_product hX hx]
  simp only [mul_one, mul_neg_one, neg_neg, Real.exp_neg]
  have hp := Real.exp_pos (Var[X;μ])
  field_simp
  ring

omit hX hx in
private lemma exp_diff {v B : ℝ} (hv : v ≤ B) (h0 : 0 ≤ v) :
    Real.exp v - 1 ≤ Real.exp B * v := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v)) (Real.exp_pos v).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith only [h,mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) h0]

/-- v≤B 时，非定奇偶差的平方均值是 O(v)，偶部是 O(v²)。 -/
theorem square_bounds {B : ℝ} (hv : Var[X;μ] ≤ B) :
    (∫ ω, (err μ X 1 ω)^2 ∂μ) ≤ Real.exp B * Var[X;μ] ∧
    (∫ ω, (evenErr μ X ω)^2 ∂μ) ≤ (Real.exp B * Var[X;μ])^2 := by
  rw [err_sq hX hx,evenErr_sq hX hx]
  have h0 := variance_nonneg X μ
  have h1 := Real.one_le_exp h0
  have h := exp_diff hv h0
  exact ⟨h,(div_le_self (sq_nonneg _) (by linarith only [h1])).trans
    (pow_le_pow_left₀ (sub_nonneg.mpr h1) h 2)⟩

end
end ConformalPhi4.Flow.Source
