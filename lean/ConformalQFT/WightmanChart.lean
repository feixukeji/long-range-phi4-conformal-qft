import ConformalQFT.WightmanMotion
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The positive projective chart. On the domain of the chart the
denominator is a multiplicative cocycle and inversion is smooth. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped Matrix ContDiff
namespace ConformalQFT.Spacetime
noncomputable section
set_option maxHeartbeats 950000
variable {A B : Motion} {x y : R3}

@[simp] lemma sectionPoint_null (x : R3) : metric (sectionPoint x) = 0 := by
  simp [metric,sectionPoint,interval]
  ring

lemma chart_section (A : Motion) (hx : denominator A.val x ≠ 0) :
    A.val *ᵥ sectionPoint x = denominator A.val x • sectionPoint (chart A.val x) := by
  let v := A.val *ᵥ sectionPoint x
  have h : metric v = 0 := (A.property.2 _).trans (sectionPoint_null _)
  change v 3 ≠ 0 at hx
  change v = v 3 • ![v 0 / v 3,v 1 / v 3,v 2 / v 3,1,
    -((v 1/v 3)^2+(v 2/v 3)^2-(v 0/v 3)^2)/2]
  funext i
  fin_cases i <;> simp <;> field_simp
  unfold metric at h
  linarith

@[simp] lemma denominator_one (x : R3) : denominator 1 x = 1 := by
  simp [denominator,sectionPoint]

@[simp] lemma chart_one (x : R3) : chart 1 x = x := by
  ext i
  fin_cases i <;> simp [chart,sectionPoint,Fin.castAdd]

lemma denominator_comp (A : Motion) (hx : denominator B.val x ≠ 0) :
    denominator (A*B).val x = denominator A.val (chart B.val x) * denominator B.val x := by
  change ((A*B).val *ᵥ sectionPoint x) 3 = _
  rw [Motion.mul_val,← Matrix.mulVec_mulVec,chart_section B hx,Matrix.mulVec_smul,
    Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

lemma chart_comp (A : Motion) (hx : denominator B.val x ≠ 0) :
    chart (A*B).val x = chart A.val (chart B.val x) := by
  ext i
  change ((A*B).val *ᵥ sectionPoint x) (i.castAdd 2) / denominator (A*B).val x = _
  rw [denominator_comp A hx,Motion.mul_val,← Matrix.mulVec_mulVec,chart_section B hx,
    Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (denominator B.val x),mul_div_mul_right _ _ hx]
  rfl

lemma denominator_reverse (hx : denominator A.val x ≠ 0) :
    denominator (A⁻¹).val (chart A.val x) = (denominator A.val x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← denominator_comp _ hx,inv_mul_cancel,Motion.one_val,denominator_one]

lemma chart_reverse (hx : denominator A.val x ≠ 0) :
    chart (A⁻¹).val (chart A.val x) = x := by
  rw [← chart_comp _ hx,inv_mul_cancel,Motion.one_val,chart_one]

lemma chart_inj (hx : denominator A.val x ≠ 0) (hy : denominator A.val y ≠ 0)
    (h : chart A.val x = chart A.val y) : x = y := by
  simpa only [chart_reverse hx,chart_reverse hy] using congrArg (chart (A⁻¹).val) h

@[fun_prop] lemma continuous_section : Continuous sectionPoint := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [sectionPoint,interval] <;> fun_prop

lemma smooth_section (A : GroupMatrix) (i : Fin 5) :
    ContDiff ℝ ∞ (fun x => (A *ᵥ sectionPoint x) i) := by
  simp only [Matrix.mulVec,dotProduct]
  refine ContDiff.sum fun j _ => contDiff_const.mul ?_
  fin_cases j <;> simp [sectionPoint,interval] <;> fun_prop

lemma smooth_denom (A : GroupMatrix) : ContDiff ℝ ∞ (denominator A) := smooth_section A 3

lemma smooth_chart {A : GroupMatrix} (hx : denominator A x ≠ 0) :
    ContDiffAt ℝ ∞ (chart A) x := by
  rw [contDiffAt_piLp]
  intro i
  exact (smooth_section A (i.castAdd 2)).contDiffAt.div (smooth_denom A).contDiffAt hx

lemma continuous_denom : Continuous (Function.uncurry denominator) := by
  exact (continuous_apply (3 : Fin 5)).comp
    (continuous_fst.matrix_mulVec (continuous_section.comp continuous_snd))

lemma positive_near (D : Set R3) (hD : IsCompact D) :
    ∀ᶠ A : Motion in 𝓝 1, ∀ x ∈ D, 0 < denominator A.val x := by
  apply hD.eventually_forall_of_forall_eventually
  intro x _
  have hc : Continuous (fun z : Motion × R3 => denominator z.1.val z.2) :=
    continuous_denom.comp (continuous_fst.subtype_val.prodMk continuous_snd)
  exact (hc.tendsto (1,x)).eventually (lt_mem_nhds (by simp))

end
end ConformalQFT.Spacetime
