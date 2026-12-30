import ConformalQFT.WightmanRotated

/-! A small Euclidean rotation sends a real spacelike gap into the
open forward tube, while keeping every strictly timelike imaginary
gap inside. This applies to either order of the two points. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace Real
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1250000
variable {n : ℕ} {z : Points n} {v : R3}

lemma back_real (v : R3) : back (realPt v) = v - v 0 • e₀ := by
  ext i; fin_cases i <;> simp [back,realPt]

lemma companion_real (v : R3) : companion (realPt v) = (-v 0) • e₀ := by
  ext i; fin_cases i <;> simp [companion,realPt]

lemma change_imag (u : Direction) (t : ℝ) (v : R3) :
    imag (changeAxes (rotationLinear u (-t)) (realPt v)) =
      Real.sin t • (⟪u.val,back (realPt v)⟫_ℝ • e₀ + v 0 • u.val) := by
  change imag (combine (rot u (-t) (back (realPt v))) (rot u (-t) (companion (realPt v)))) = _
  have h₀ : back (realPt v) 0 = 0 := by simp [back_real]
  have h₁ : ⟪u.val,companion (realPt v)⟫_ℝ = 0 := by
    rw [companion_real,real_inner_smul_right,time_coord',dir_time,mul_zero]
  have h₂ : companion (realPt v) 0 = -v 0 := by simp [companion_real]
  ext i
  fin_cases i
  · simp [imag,combine,wick,rot_time,h₀,-Complex.ofReal_sin]
  · simp [imag,combine,wick,rot,h₁,h₂,-Complex.ofReal_sin,show companion (realPt v) 1 = 0 by simp [companion_real]]
    ring
  · simp [imag,combine,wick,rot,h₁,h₂,-Complex.ofReal_sin,show companion (realPt v) 2 = 0 by simp [companion_real]]
    ring

lemma rotate_spacelike (hv : 0 < interval v) :
    ∃ u : Direction, ∀ᶠ t in 𝓝[>] (0:ℝ), changeAxes (rotationLinear u (-t)) (realPt v) ∈ upper := by
  let w := back (realPt v)
  have hw : w 0 = 0 := by simp [w,back_real]
  have hn : (v 0)^2 < ‖w‖^2 := by
    rw [norm_spatial w hw,show w 1 = v 1 by simp [w,back_real],show w 2 = v 2 by simp [w,back_real]]
    exact sub_pos.mp hv
  have hp : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  let u : Direction := ⟨‖w‖⁻¹ • w,by simp [hw],by
    rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']⟩
  have h₁ : ⟪u.val,w⟫_ℝ = ‖w‖ := by
    change ⟪‖w‖⁻¹ • w,w⟫_ℝ = _
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hp.ne']
  have h₂ : timelike (‖w‖ • e₀ + v 0 • u.val) := by
    have hu := norm_spatial u.val (dir_time _)
    rw [u.property.2,one_pow] at hu
    constructor
    · simpa using hp
    simp only [interval,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,e₀_one,e₀_two,
      e₀_time,dir_time,mul_zero,zero_add,mul_one,add_zero,mul_pow,← mul_add,← hu, mul_one]
    exact sub_neg.mpr hn
  refine ⟨u,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds Real.pi_pos)] with t ht ht'
  change timelike (imag _)
  rw [change_imag,h₁]
  exact time_smul h₂ (Real.sin_pos_of_pos_of_lt_pi ht ht')

lemma rotation_turn (u : Direction) (a : TubePoint) :
    Tendsto (fun t : ℝ => changeAxes (rotationLinear u (-t)) a) (𝓝[>] 0) (𝓝 a) := by
  have h : Continuous (fun t : ℝ => combine (rot u (-t) (back a)) (rot u (-t) (companion a))) := by
    unfold combine rot
    fun_prop
  simpa only [neg_zero,rot_zero,combine_original] using!
    (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

def turnable (z : Points n) := ∃ R : AxisMap, changeAll R z ∈ tube n

lemma turnable_of_gaps (hv : 0 < interval v)
    (hz : ∀ i j, i < j → z j-z i ∈ upper ∨ z j-z i = realPt v) : turnable z := by
  obtain ⟨u,hu⟩ := rotate_spacelike hv
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), changeAll (rotationLinear u (-t)) z ∈ tube n := by
    change ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i < j →
      changeAxes (rotationLinear u (-t)) (z j)-changeAxes (rotationLinear u (-t)) (z i) ∈ upper
    simp only [eventually_all,change_sub]
    intro i j hij
    rcases hz i j hij with h|h
    · exact (rotation_turn u _).eventually (upper_open.mem_nhds h)
    rwa [h]
  obtain ⟨t,ht⟩ := h.exists
  exact ⟨_,ht⟩

end
end ConformalQFT.Spacetime.Wick
