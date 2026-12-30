import ConformalPhi4.BMSEstimates
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-! Invariance of the fluctuation law under covariance-preserving changes of coordinates. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace ConformalPhi4.BMS

open Flow Flow.FC

private theorem centeredGaussianVector_ext {ι : Type*} [Fintype ι]
    {μ ν : Measure (ι → ℝ)} [IsGaussian μ] [IsGaussian ν]
    (hμ : ∀ i, ∫ x, x i ∂μ = 0) (hν : ∀ i, ∫ x, x i ∂ν = 0)
    (hcov : ∀ i j, ∫ x, x i * x j ∂μ = ∫ x, x i * x j ∂ν) : μ = ν := by
  classical
  let pr (i : ι) : StrongDual ℝ (ι → ℝ) := ContinuousLinearMap.proj i
  have h₂μ : MemLp id 2 μ := IsGaussian.memLp_two_id
  have h₂ν : MemLp id 2 ν := IsGaussian.memLp_two_id
  apply IsGaussian.ext_covarianceBilinDual
  · funext i
    change pr i (∫ x, id x ∂μ) = pr i (∫ x, id x ∂ν)
    rw [← (pr i).integral_comp_comm (h₂μ.integrable (by norm_num)),
      ← (pr i).integral_comp_comm (h₂ν.integrable (by norm_num))]
    exact (hμ i).trans (hν i).symm
  · have hpr i j : covarianceBilinDual μ (pr i) (pr j) = covarianceBilinDual ν (pr i) (pr j) := by
      rw [covarianceBilinDual_apply h₂μ, covarianceBilinDual_apply h₂ν]
      change (∫ x, (x i - ∫ z, z i ∂μ) * (x j - ∫ z, z j ∂μ) ∂μ) =
        (∫ x, (x i - ∫ z, z i ∂ν) * (x j - ∫ z, z j ∂ν) ∂ν)
      simp only [hμ, hν, sub_zero, hcov]
    have hs (A : StrongDual ℝ (ι → ℝ)) : A = ∑ i, A (Pi.single i 1) • pr i := by
      ext x
      rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : ι => ℝ) A x]
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, pr,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [show Pi.single i (x i) = x i • (Pi.single i (1 : ℝ)) by
        funext j
        by_cases h : j = i <;> simp [Pi.single_apply, h], map_smul]
      exact mul_comm _ _
    apply ContinuousLinearMap.ext
    intro A
    apply ContinuousLinearMap.ext
    intro B
    rw [hs A, hs B]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, hpr]

/-- The finite dimensional centered Gaussian laws determine the measure on smooth fields. -/
theorem centeredGaussianSm_ext {μ ν : Measure Sm}
    (hμ : IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x) μ)
    (hν : IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x) ν)
    (hm : ∀ x, ∫ φ : Sm, (φ : E3 → ℝ) x ∂μ = 0)
    (hn : ∀ x, ∫ φ : Sm, (φ : E3 → ℝ) x ∂ν = 0)
    (hc : ∀ x y, ∫ φ : Sm, (φ : E3 → ℝ) x * (φ : E3 → ℝ) y ∂μ =
      ∫ φ : Sm, (φ : E3 → ℝ) x * (φ : E3 → ℝ) y ∂ν) : μ = ν := by
  haveI := hμ.isProbabilityMeasure
  haveI := hν.isProbabilityMeasure
  let ev : Sm → E3 → ℝ := Subtype.val
  have hev : Measurable ev := measurable_subtype_coe
  have heq : μ.map ev = ν.map ev := by
    apply IsProjectiveLimit.unique (P := fun I => (μ.map ev).map I.restrict) (fun I => rfl)
    intro I
    have hI : Measurable (I.restrict : (E3 → ℝ) → I → ℝ) :=
      measurable_pi_lambda _ fun _ => measurable_pi_apply _
    change (ν.map ev).map I.restrict = (μ.map ev).map I.restrict
    rw [Measure.map_map hI hev, Measure.map_map hI hev]
    haveI : IsGaussian (μ.map (I.restrict ∘ ev)) := (hμ.hasGaussianLaw I).isGaussian_map
    haveI : IsGaussian (ν.map (I.restrict ∘ ev)) := (hν.hasGaussianLaw I).isGaussian_map
    have hsample (τ : Measure Sm) : AEMeasurable (I.restrict ∘ ev) τ := (hI.comp hev).aemeasurable
    apply centeredGaussianVector_ext
    · intro i
      rw [integral_map (hsample ν) (measurable_pi_apply i).aestronglyMeasurable]
      exact hn i
    · intro i
      rw [integral_map (hsample μ) (measurable_pi_apply i).aestronglyMeasurable]
      exact hm i
    · intro i j
      rw [integral_map (hsample ν) (by fun_prop), integral_map (hsample μ) (by fun_prop)]
      exact (hc i j).symm
  ext A hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply hev hB, heq, Measure.map_apply hev hB]

/-- Pullback of a smooth field by a smooth coordinate map. -/
def composeSmooth (θ : E3 → E3) (hθ : ContDiff ℝ ∞ θ) (φ : Sm) : Sm :=
  ⟨(φ : E3 → ℝ) ∘ θ, (sm φ).comp hθ⟩

/-- A smooth spatial symmetry of the covariance preserves the fluctuation law. -/
theorem FluctuationLaw.measurePreserving_composeSmooth {K₁ ε : ℝ} {σ L : ℕ}
    {D : CovarianceData K₁ σ L ε} (M : FluctuationLaw D) (θ : E3 → E3) (hθ : ContDiff ℝ ∞ θ)
    (hc : ∀ x y, (D.Γ : E3 → ℝ) (θ x - θ y) = (D.Γ : E3 → ℝ) (x - y)) :
    MeasurePreserving (composeSmooth θ hθ) M.P M.P := by
  have hm : Measurable (composeSmooth θ hθ) := meas_iff.2 fun x => ev_meas_at (θ x)
  refine ⟨hm, ?_⟩
  have hg : IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x)
      (M.P.map (composeSmooth θ hθ)) := by
    refine ⟨fun I => ⟨?_⟩⟩
    have hev : Measurable (fun φ : Sm => I.restrict (φ : E3 → ℝ)) :=
      measurable_pi_lambda _ fun x => ev_meas_at x
    rw [Measure.map_map hev hm]
    exact ((M.gaussian.comp_right θ).hasGaussianLaw I).isGaussian_map
  refine centeredGaussianSm_ext hg M.gaussian (fun x => ?_) M.centered (fun x y => ?_)
  · rw [integral_map hm.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    exact M.centered (θ x)
  · have hxy : Measurable (fun φ : Sm => (φ : E3 → ℝ) x * (φ : E3 → ℝ) y) :=
      (ev_meas_at x).mul (ev_meas_at y)
    rw [integral_map hm.aemeasurable hxy.aestronglyMeasurable]
    exact (M.covariance (θ x) (θ y)).trans ((hc x y).trans (M.covariance x y).symm)


/-- Translation on smooth fields, with the inverse shift in the argument. -/
def shiftSmooth (a : E3) (φ : Sm) : Sm :=
  composeSmooth (fun z => z - a) (contDiff_id.sub contDiff_const) φ

@[simp] theorem shiftSmooth_apply (a : E3) (φ : Sm) (x : E3) :
    (shiftSmooth a φ : E3 → ℝ) x = (φ : E3 → ℝ) (x - a) := rfl

theorem pd_shiftSmooth (a : E3) (ν : Fin 3) (φ : Sm) : pd ν (shiftSmooth a φ) = shiftSmooth a (pd ν φ) := by
  ext z
  rw [pd_apply, shiftSmooth_apply, pd_apply]
  have h := (sm_diff φ (z - a)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const a)
  change fderiv ℝ (fun y => (φ : E3 → ℝ) (y - a)) z _ = _
  change HasFDerivAt (fun y => (φ : E3 → ℝ) (y - a)) _ z at h
  rw [h.fderiv]
  rfl

theorem pa_shiftSmooth (a : E3) (b : MultiIndex) (φ : Sm) : pa b (shiftSmooth a φ) = shiftSmooth a (pa b φ) := by
  have ht (ν : Fin 3) (n : ℕ) (f : Sm) :
      ((pd ν : Module.End ℝ Sm) ^ n) (shiftSmooth a f) = shiftSmooth a (((pd ν : Module.End ℝ Sm) ^ n) f) := by
    induction n generalizing f with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, pd_shiftSmooth, ih]
  simp only [pa, Module.End.mul_apply, ht]

theorem FluctuationLaw.measurePreserving_shiftSmooth {K₁ ε : ℝ} {σ L : ℕ}
    {D : CovarianceData K₁ σ L ε} (M : FluctuationLaw D) (a : E3) :
    MeasurePreserving (shiftSmooth a) M.P M.P := by
  refine M.measurePreserving_composeSmooth (fun z => z - a) (contDiff_id.sub contDiff_const) ?_
  intro x y
  congr 1
  abel


private noncomputable def reflectLinear (i : Fin 3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.pi fun j => if j = i then -ContinuousLinearMap.proj j else ContinuousLinearMap.proj j

@[simp] theorem reflectE_apply (i : Fin 3) (x : E3) (j : Fin 3) :
    reflectE i x j = if j = i then -x j else x j := rfl

private theorem reflectLinear_eq (i : Fin 3) : ⇑(reflectLinear i) = reflectE i := by
  funext x j
  rw [reflectE_apply]
  by_cases h : j = i <;> simp [reflectLinear, h]

/-- Reflect one spatial coordinate of a smooth field. -/
noncomputable def reflectSmooth (i : Fin 3) (φ : Sm) : Sm :=
  composeSmooth (reflectE i) (reflectLinear_eq i ▸ (reflectLinear i).contDiff) φ

@[simp] theorem reflectSmooth_apply (i : Fin 3) (φ : Sm) (x : E3) :
    (reflectSmooth i φ : E3 → ℝ) x = (φ : E3 → ℝ) (reflectE i x) := rfl

theorem pd_reflectSmooth (i ν : Fin 3) (φ : Sm) : pd ν (reflectSmooth i φ) =
    (if ν = i then (-1 : ℝ) else 1) • reflectSmooth i (pd ν φ) := by
  ext x
  rw [pd_apply]
  have h := (sm_diff φ (reflectE i x)).hasFDerivAt.comp x
    ((reflectLinear_eq i) ▸ (reflectLinear i).hasFDerivAt)
  change fderiv ℝ ((φ : E3 → ℝ) ∘ reflectE i) x (Pi.single ν 1) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  have hsingle : reflectLinear i (Pi.single ν 1) = (if ν = i then (-1 : ℝ) else 1) • (Pi.single ν 1 : E3) := by
    rw [congrFun (reflectLinear_eq i) (Pi.single ν 1)]
    funext j
    by_cases hj : j = ν <;> simp [hj, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsingle, map_smul]
  change (if ν = i then (-1 : ℝ) else 1) * (fderiv ℝ (φ : E3 → ℝ) (reflectE i x) (Pi.single ν 1)) =
    (if ν = i then (-1 : ℝ) else 1) * (pd ν φ : E3 → ℝ) (reflectE i x)
  rw [pd_apply]

theorem pa_reflectSmooth (i : Fin 3) (b : MultiIndex) (φ : Sm) :
    pa b (reflectSmooth i φ) = ((-1 : ℝ) ^ b i) • reflectSmooth i (pa b φ) := by
  have hp (ν : Fin 3) (n : ℕ) (f : Sm) :
      ((pd ν : Module.End ℝ Sm) ^ n) (reflectSmooth i f) =
        (if ν = i then (-1 : ℝ) else 1) ^ n • reflectSmooth i (((pd ν : Module.End ℝ Sm) ^ n) f) := by
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, pd_reflectSmooth, map_smul, ih,
        smul_smul, pow_succ, mul_comm]
  simp only [pa, Module.End.mul_apply, hp, map_smul, smul_smul]
  fin_cases i <;> simp

theorem FluctuationLaw.measurePreserving_reflectSmooth {K₁ ε : ℝ} {σ L : ℕ}
    {D : CovarianceData K₁ σ L ε} (M : FluctuationLaw D) (i : Fin 3) :
    MeasurePreserving (reflectSmooth i) M.P M.P := by
  refine M.measurePreserving_composeSmooth (reflectE i) (reflectLinear_eq i ▸ (reflectLinear i).contDiff) ?_
  intro x y
  rw [← reflectLinear_eq i, ← map_sub, reflectLinear_eq]
  exact D.reflection i (x - y)

end ConformalPhi4.BMS
