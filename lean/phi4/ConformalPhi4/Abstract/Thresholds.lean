import ConformalPhi4.Abstract.Calibration
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000


/-- Choose the test amplitude from the preliminary shell bounds alone.
x,y stand for the second and fourth integrals, z for the missing variance. -/
theorem probe_amplitude {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ t : ℝ, 1 ≤ t ∧ ∀ x y z : ℝ, a ≤ x → x ≤ B → a ≤ y → z ≤ B →
      a ≤ t^2*x ∧ 1 ≤ t^4*y - 6*z*t^2*x := by
  let t := 1 + (1+6*B^2)/a
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : 1 ≤ t^2 := one_le_pow₀ ht
  have h : 1+6*B^2 ≤ t^2 * a := by
    have he : (t-1)*a = 1+6*B^2 := by unfold t; rw [add_sub_cancel_left,div_mul_cancel₀ _ ha.ne']
    nlinarith [mul_le_mul_of_nonneg_right (show t ≤ t^2 by nlinarith) ha.le]
  refine ⟨t,ht,fun x y z hx hx' hy hz => ?_⟩
  have hx₀ := ha.le.trans hx
  have hz' : z*x ≤ B^2 := by rw [sq]; exact mul_le_mul hz hx' hx₀ hB
  have hy' : 1 ≤ t^2*y - 6*z*x := by
    linarith [mul_le_mul_of_nonneg_left hy (sq_nonneg t)]
  exact ⟨hx.trans (le_mul_of_one_le_left hx₀ ht'),by
    linarith only [ht',mul_le_mul_of_nonneg_left hy' (sq_nonneg t)]⟩

/-- After fixing t and its response constants, all three costs are absorbed
uniformly on a preliminary family with the given positive lower margin. -/
theorem probe_margin (K E D : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ G : ℝ, 2*c ≤ G →
      c + K * ε^(1/3:ℝ) + D * ε^(1/2:ℝ) + E * ε^(1/4:ℝ) ≤ G := by
  let f := fun ε : ℝ => c + K * ε^(1/3:ℝ) + D * ε^(1/2:ℝ) + E * ε^(1/4:ℝ)
  have h : Continuous f := by unfold f; fun_prop (disch := norm_num)
  have h₀ : f 0 = c := by
    unfold f; simp
  have H := (h.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  rw [h₀] at H
  filter_upwards [H.eventually_le_const (show c < 2*c by linarith)] with ε hε
  exact fun G hG => hε.trans hG
end ConformalPhi4.Abstract
