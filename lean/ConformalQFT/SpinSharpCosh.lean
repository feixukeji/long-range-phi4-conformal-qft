import ConformalQFT.SpinSharpCurve
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The quartic limit of the Curie–Weiss block. In addition to the
pointwise limit we need eventual domination by every Gaussian. -/
namespace ConformalQFT.Lattice.SpinSharp
open Filter Topology Set Real
noncomputable section
set_option maxHeartbeats 900000

def defect (x : ℝ) := x^2/2 - log (cosh x)
private def slopeD (x : ℝ) := x - sinh x / cosh x

@[simp] lemma defect_zero : defect 0 = 0 := by simp [defect]

lemma defect_nn (x : ℝ) : 0 ≤ defect x := by
  rw [defect, sub_nonneg, log_le_iff_le_exp (cosh_pos x)]
  exact cosh_le_exp_half_sq x

private lemma d1 (x : ℝ) : HasDerivAt defect (slopeD x) x := by
  have h := (((hasDerivAt_id' x).pow 2).div_const 2).sub
    ((hasDerivAt_cosh x).log (cosh_pos x).ne')
  unfold defect slopeD
  convert h using 1 <;> try rfl
  norm_num

private lemma d2 (x : ℝ) : HasDerivAt slopeD ((sinh x / cosh x)^2) x := by
  have h := (hasDerivAt_id' x).sub
    ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne')
  unfold slopeD
  convert h using 1 <;> try rfl
  have := cosh_pos x
  field_simp
  ring

lemma continuous_defect : Continuous defect :=
  continuous_iff_continuousAt.mpr fun x => (d1 x).continuousAt

private lemma ratio_limit : Tendsto (fun x => defect x / x^4) (𝓝[>] (0:ℝ)) (𝓝 (1/12)) := by
  have h4 (x : ℝ) : HasDerivAt (fun y => y^4) (4*x^3) x := by
    simpa using! (hasDerivAt_id' x).pow 4
  have h3 (x : ℝ) : HasDerivAt (fun y => 4*y^3) (12*x^2) x := by
    convert ((hasDerivAt_id' x).pow 3).const_mul 4 using 1 <;> try rfl
    norm_num
    ring
  refine HasDerivAt.lhopital_zero_right_on_Ico zero_lt_one (fun x _ => d1 x) (fun x _ => h4 x)
    continuous_defect.continuousOn (by fun_prop) (fun x hx => ?_) defect_zero (by norm_num) ?_
  · exact ne_of_gt (by have := hx.1; positivity)
  refine HasDerivAt.lhopital_zero_right_on_Ico zero_lt_one (fun x _ => d2 x) (fun x _ => h3 x)
    (fun x _ => (d2 x).continuousAt.continuousWithinAt) (by fun_prop)
    (fun x hx => ?_) (by simp [slopeD]) (by norm_num) ?_
  · exact ne_of_gt (by have := hx.1; positivity)
  have hs : Tendsto (fun x => sinh x / x) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using (hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hc := continuous_cosh.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
  have h := ((hs.div hc (cosh_pos 0).ne').pow 2).div_const 12
  simp only [cosh_zero,div_one,one_pow] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  have := cosh_pos x
  simp only [Pi.div_apply]
  field_simp

private lemma slope_lower (x : ℝ) (hx : 0 ≤ x) : 2 * defect x ≤ x * slopeD x := by
  let F (y : ℝ) := y * slopeD y - 2 * defect y
  let d (y : ℝ) := slopeD y + y*(sinh y / cosh y)^2 - 2 * slopeD y
  have hd (y : ℝ) : HasDerivAt F (d y) y := by
    simpa only [one_mul] using! ((hasDerivAt_id' y).mul (d2 y)).sub ((d1 y).const_mul 2)
  have hm : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt) fun y hy => ?_
    have hy' : 0 ≤ y := interior_subset hy
    have h := (self_le_sinh_iff.mpr hy').trans
      (le_mul_of_one_le_right (sinh_nonneg_iff.mpr hy') (one_le_cosh y))
    have := cosh_pos y
    unfold d slopeD
    field_simp
    linarith only [h,congrArg (y * ·) (cosh_sq_sub_sinh_sq y)]
  have h := hm (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hx) hx
  simpa [F,sub_nonneg] using h

private lemma ratio_mono : MonotoneOn (fun y => defect y / y^2) (Ioi 0) := by
  have hd (y : ℝ) (hy : 0 < y) := (d1 y).div ((hasDerivAt_id' y).pow 2)
    (show y^2 ≠ 0 by positivity)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun y hy =>
    (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
  intro y hy
  have hy' : 0 < y := interior_subset hy
  rw [(show (fun y => defect y / y^2) = defect / (fun y => y)^2 from rfl), (hd y hy').deriv]
  apply div_nonneg _ (sq_nonneg _)
  norm_num
  linarith only [mul_le_mul_of_nonneg_left (slope_lower y hy'.le) hy'.le]

def blockCost (n : ℕ) (x : ℝ) := (n:ℝ)^4 * defect (x/n)

lemma cost_limit (x : ℝ) :
    Tendsto (fun n => blockCost n x) atTop (𝓝 (x^4/12)) := by
  by_cases hx : x = 0
  · simp [blockCost,hx]
  have hp := abs_pos.mpr hx
  have ht : Tendsto (fun n : ℕ => |x|/(n:ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hp (Nat.cast_pos.mpr hn)
  rw [show x^4/12 = 1/12 * x^4 by ring]
  refine ((ratio_limit.comp ht).mul_const (x^4)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : defect (|x|/(n:ℝ)) = defect (x/n) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · simp [defect,abs_of_nonpos h,neg_div]
  simp only [Function.comp_apply,h,blockCost,div_pow,show |x|^4 = x^4 by
    rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,sq_abs,pow_mul]]
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp

lemma cost_lower (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ, L*x^2 - C ≤ blockCost n x := by
  let M := 12*L+1
  have hM : 0 < M := by unfold M; positivity
  have hM' : L*M^2 < M^4/12 := by
    have h : 12*L < M^2 := by unfold M; nlinarith
    nlinarith only [mul_lt_mul_of_pos_right h (sq_pos_of_pos hM)]
  refine ⟨L*M^2,?_⟩
  filter_upwards [(cost_limit M).eventually (lt_mem_nhds hM'),eventually_gt_atTop 0] with n hn hn'
  intro x
  have hn0 : 0 < (n:ℝ) := by positivity
  rcases le_total |x| M with hx|hx
  · have hh : x^2 ≤ M^2 := by rw [← sq_abs]; gcongr
    exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hh hL.le)).trans
      (mul_nonneg (by positivity) (defect_nn _))
  have h := ratio_mono (div_pos hM hn0) (div_pos (hM.trans_le hx) hn0)
    (div_le_div_of_nonneg_right hx hn0.le)
  have he : defect (|x|/n) = defect (x/n) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · simp [defect,abs_of_nonpos h,neg_div]
  dsimp only at h
  rw [he, div_le_div_iff₀ (by positivity) (by have := hM.trans_le hx; positivity),
    div_pow,div_pow,sq_abs] at h
  field_simp at h
  apply le_trans (sub_le_self _ (by positivity))
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hM)).mp
  change L*M^2 < (n:ℝ)^4 * defect (M/n) at hn
  unfold blockCost
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_right hn.le (sq_nonneg x)]

end
end ConformalQFT.Lattice.SpinSharp
