import ConformalQFT.WightmanPull
import Mathlib.MeasureTheory.Function.Jacobian

/-! The conformal Jacobian on the real chart follows by taking the
diagonal limit of the two-point interval identity and determinants
in the resulting Lorentzian inner-product identity. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1300000
variable {A : Motion} {x y : R3}

lemma sqr_real (x y : R3) : sqr (realPt x-realPt y) = (interval (x-y) : ℂ) := by
  simp [sqr,realPt,interval]

lemma real_interval (hx : denominator A.val x ≠ 0) (hy : denominator A.val y ≠ 0) :
    interval (x-y) = denominator A.val x * denominator A.val y *
      interval (chart A.val x-chart A.val y) := by
  have h := distance (extend_orthogonal A) (z := realPt x) (w := realPt y)
    (by rwa [real_denom,Complex.ofReal_ne_zero]) (by rwa [real_denom,Complex.ofReal_ne_zero])
  rw [sqr_real,real_act,real_act,sqr_real,real_denom,real_denom] at h
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_mul] using h)

lemma interval_smul (r : ℝ) (x : R3) : interval (r • x) = r^2*interval x := by
  simp only [interval,PiLp.smul_apply,smul_eq_mul]; ring

lemma differential_interval (hx : denominator A.val x ≠ 0) (v : R3) :
    interval (denominator A.val x • fderiv ℝ (chart A.val) x v) = interval v := by
  have hd := (smooth_chart hx).differentiableAt (by simp)
  have h := (hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have h₁ : Tendsto (fun t : ℝ => denominator A.val (x+t • v)) (𝓝[>] 0) (𝓝 (denominator A.val x)) := by
    have h' : Continuous (fun t : ℝ => denominator A.val (x+t • v)) :=
      (smooth_denom _).continuous.comp (by fun_prop)
    simpa using (h'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h₂ := (h₁.mul_const (denominator A.val x)).mul
    (((show Continuous interval by unfold interval; fun_prop).tendsto _).comp h)
  rw [interval_smul,sq]
  refine tendsto_nhds_unique_of_eventuallyEq h₂ tendsto_const_nhds ?_
  filter_upwards [h₁.eventually_ne hx,self_mem_nhdsWithin] with t ht ht'
  dsimp only [Function.comp_apply]
  have he := real_interval ht hx
  rw [add_sub_cancel_left,interval_smul] at he
  rw [interval_smul,mul_left_comm,← he,← mul_assoc,← mul_pow,inv_mul_cancel₀
    (show t ≠ 0 from (show 0 < t from ht').ne'),one_pow,one_mul]

def signMap : R3 →ₗ[ℝ] R3 := timePlane.linear.toLinearEquiv.toLinearMap

lemma sign_pair (x y : R3) :
    ⟪signMap x,y⟫_ℝ = x 1*y 1+x 2*y 2-x 0*y 0 := by
  change ⟪flip x,y⟫_ℝ = _
  rw [flip_formula]
  simp [PiLp.inner_apply,Fin.sum_univ_three]
  ring

lemma sign_polar (x y : R3) :
    2*⟪signMap x,y⟫_ℝ = interval (x+y) - interval x - interval y := by
  rw [sign_pair]
  simp only [interval,PiLp.add_apply]; ring

lemma real_det_adjoint (L : R3 →ₗ[ℝ] R3) : (LinearMap.adjoint L).det = L.det := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint,Matrix.det_conjTranspose,
    LinearMap.det_toMatrix,star_trivial]

lemma lorentz_det (L : R3 →ₗ[ℝ] R3) (h : ∀ x, interval (L x) = interval x) : |L.det| = 1 := by
  have he : (LinearMap.adjoint L).comp (signMap.comp L) = signMap := by
    apply LinearMap.ext
    intro x
    refine ext_inner_right ℝ fun y => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.adjoint_inner_left]
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [sign_polar,sign_polar,← map_add,h,h,h]
  have hs : signMap.det ≠ 0 := by
    have hh : signMap.comp signMap = LinearMap.id := LinearMap.ext flip_twice
    have h₁ := congrArg LinearMap.det hh
    rw [LinearMap.det_comp,LinearMap.det_id] at h₁
    exact left_ne_zero_of_mul (by rw [h₁]; norm_num)
  have ht := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_comp,real_det_adjoint,mul_left_comm,← sq] at ht
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,one_pow]
  exact mul_left_cancel₀ hs (ht.trans (mul_one _).symm)

lemma chart_det (hx : 0 < denominator A.val x) :
    |(fderiv ℝ (chart A.val) x).det| = ((denominator A.val x)^3)⁻¹ := by
  let L := (fderiv ℝ (chart A.val) x).toLinearMap
  have h := lorentz_det (denominator A.val x • L) (differential_interval hx.ne')
  rw [LinearMap.det_smul,show Module.finrank ℝ R3 = 3 by simp,abs_mul,
    abs_of_pos (pow_pos hx 3)] at h
  exact eq_inv_of_mul_eq_one_right h

end
end ConformalQFT.Spacetime.Projective
