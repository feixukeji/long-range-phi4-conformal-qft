import ConformalPhi4.WardBulkDyadic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Normed.Group.Uniform

/-! Additivity and the Fréchet derivative in the box norm. -/
open Filter Topology
namespace ConformalPhi4.BMS
noncomputable section
set_option maxHeartbeats 1200000
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r C M : ℝ} {f : E → V}

namespace MixedIncrements
variable (H : MixedIncrements f r C M) {g : E → V}
  (ht : ∀ x, Tendsto (sec f x) atTop (𝓝 (g x)))
include H

lemma sec_mixed (n : ℕ) (x y : E) (hx : ‖small n x‖ ≤ r) (hy : ‖small n y‖ ≤ r) :
    ‖sec f (x+y) n - sec f y n - sec f x n‖ ≤ (C*‖x‖) * ‖small n y‖ := by
  have e : small n (x+y) = small n x + small n y := smul_add _ _ _
  rw [sec,sec,sec,e,← smul_sub,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (H.second _ _ hx hy) (by positivity : (0:ℝ) ≤ 2^n)).trans_eq ?_
  rw [small_norm n x]; field_simp

include ht in
lemma limit_add (x y : E) : g (x+y) = g x + g y := by
  have hl := (((ht (x+y)).sub (ht y)).sub (ht x)).norm
  have h₀ := (small_limit y).const_mul (C*‖x‖)
  rw [mul_zero] at h₀
  have he : ‖g (x+y)-g y-g x‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto hl h₀ ?_
    filter_upwards [(small_limit x).eventually_le_const H.radius,
      (small_limit y).eventually_le_const H.radius] with n hn hm using H.sec_mixed n x y hn hm
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp (norm_le_zero_iff.mp he))

include ht in
lemma limit_bound (x : E) : ‖g x‖ ≤ M*‖x‖ := by
  refine le_of_tendsto (ht x).norm ?_
  filter_upwards [(small_limit x).eventually_le_const H.radius] with n hn
  rw [sec,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (H.first _ hn) (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq ?_
  rw [small_norm]; field_simp

theorem derivative [CompleteSpace V] :
    ∃ D : E →L[ℝ] V, HasFDerivAt f D 0 ∧ ∀ x, ‖D x‖ ≤ M*‖x‖ := by
  choose g hg using H.sec_limit
  let a : E →+ V :=
    { toFun := g
      map_zero' := norm_le_zero_iff.mp ((H.limit_bound hg 0).trans (by simp))
      map_add' := H.limit_add hg }
  have ha := AddMonoidHomClass.continuous_of_bound a M (H.limit_bound hg)
  let D := a.toRealLinearMap ha
  refine ⟨D,?_,H.limit_bound hg⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound C ?_).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  filter_upwards [Metric.ball_mem_nhds (0:E) H.radius] with x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  rw [zero_add,Real.norm_of_nonneg (sq_nonneg _)]
  exact H.sec_error (hg x) hx.le

end MixedIncrements
end
end ConformalPhi4.BMS
