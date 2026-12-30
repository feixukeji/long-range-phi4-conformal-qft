import ConformalQFT.WightmanMomentum

/-! Elementary forward tube geometry and the phase convention.
The forward tube here uses the complex Minkowski time coordinate. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 850000
variable {x y : R3} {z w : TubePoint}

lemma pair_pos (hx : x ∈ forward) (hy : y ∈ forward) : 0 ≤ pairing x y := by
  have hx' : x 1 ^ 2 + x 2 ^ 2 ≤ x 0 ^ 2 := sub_nonpos.mp hx.2
  have hy' : y 1 ^ 2 + y 2 ^ 2 ≤ y 0 ^ 2 := sub_nonpos.mp hy.2
  have h := mul_le_mul hx' hy' (by positivity) (sq_nonneg _)
  have h' : x 1*y 1+x 2*y 2 ≤ x 0*y 0 := by
    apply le_of_sq_le_sq _ (mul_nonneg hx.1 hy.1)
    rw [mul_pow]
    exact le_trans (by nlinarith only [sq_nonneg (x 1*y 2-x 2*y 1)]) h
  unfold pairing
  linarith

lemma time_forward (hx : timelike x) : x ∈ forward := ⟨hx.1.le,hx.2.le⟩
lemma forward_zero : (0:R3) ∈ forward := by simp [forward,interval]

lemma forward_smul (hx : x ∈ forward) {r : ℝ} (hr : 0 ≤ r) : r • x ∈ forward := by
  refine ⟨mul_nonneg hr hx.1,?_⟩
  simp only [interval,PiLp.smul_apply,smul_eq_mul,mul_pow,← mul_add,← mul_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.2

lemma forward_add (hx : x ∈ forward) (hy : y ∈ forward) : x+y ∈ forward := by
  refine ⟨add_nonneg hx.1 hy.1,?_⟩
  have h := pair_pos hx hy
  have h₁ := hx.2
  have h₂ := hy.2
  simp only [interval,pairing,PiLp.add_apply] at h h₁ h₂ ⊢
  linarith

lemma time_add (hx : timelike x) (hy : y ∈ forward) : timelike (x+y) := by
  refine ⟨add_pos_of_pos_of_nonneg hx.1 hy.1,?_⟩
  have h := pair_pos (time_forward hx) hy
  have h₁ := hx.2
  have h₂ := hy.2
  simp only [interval,pairing,PiLp.add_apply] at h h₁ h₂ ⊢
  linarith

lemma time_smul (hx : timelike x) {r : ℝ} (hr : 0 < r) : timelike (r • x) := by
  refine ⟨mul_pos hr hx.1,?_⟩
  simp only [interval,PiLp.smul_apply,smul_eq_mul,mul_pow,← mul_add,← mul_sub]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hr) hx.2

lemma timelike_open : IsOpen {x | timelike x} :=
  (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt (show Continuous interval by unfold interval; fun_prop) continuous_const)

lemma forward_closed : IsClosed forward :=
  (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_le (show Continuous interval by unfold interval; fun_prop) continuous_const)

@[fun_prop] lemma imag_continuous : Continuous imag :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => Complex.continuous_im.comp
    (continuous_apply i))

@[simp] lemma imag_zero : imag 0 = 0 := by ext; simp [imag]
@[simp] lemma imag_add (z w : TubePoint) : imag (z+w) = imag z + imag w := by
  ext; simp [imag]
@[simp] lemma imag_sub (z w : TubePoint) : imag (z-w) = imag z - imag w := by
  ext; simp [imag]
@[simp] lemma imag_smul (r : ℝ) (z : TubePoint) : imag (r • z) = r • imag z := by
  ext; simp [imag]
@[simp] lemma imag_wick (x : R3) : imag (wick x) = x 0 • e₀ := by
  ext i
  fin_cases i <;> simp [imag,wick]

def upper := {z : TubePoint | timelike (imag z)}
def closedUpper := {z : TubePoint | imag z ∈ forward}

lemma upper_open : IsOpen upper := timelike_open.preimage imag_continuous
lemma upper_sub : upper ⊆ closedUpper := fun _ h => time_forward h
lemma upper_add (hz : z ∈ upper) (hw : w ∈ closedUpper) : z+w ∈ upper := by
  change timelike (imag _)
  rw [imag_add]
  exact time_add hz hw
lemma closedUpper_add (hz : z ∈ closedUpper) (hw : w ∈ closedUpper) : z+w ∈ closedUpper := by
  change imag _ ∈ forward
  rw [imag_add]
  exact forward_add hz hw
lemma wick_mem_closed (hx : 0 ≤ x 0) : wick x ∈ closedUpper := by
  change imag _ ∈ forward
  rw [imag_wick]
  exact forward_smul (by simp [forward,interval]) hx

def realPt (x : R3) : TubePoint := fun i => ↑(x i)
@[simp] lemma realPt_add (x y : R3) : realPt (x+y) = realPt x + realPt y := by
  ext; simp [realPt]
@[simp] lemma realPt_zero : realPt 0 = 0 := by ext; simp [realPt]
@[simp] lemma imag_realPt (x : R3) : imag (realPt x) = 0 := by ext; simp [realPt,imag]
lemma realPt_closed (x : R3) : realPt x ∈ closedUpper := by
  change imag _ ∈ forward
  rw [imag_realPt]
  exact forward_zero

def phase (p : R3) (z : TubePoint) :=
  Complex.exp (((p 0:ℂ)*z 0 - (p 1:ℂ)*z 1 - (p 2:ℂ)*z 2)*Complex.I)

@[simp] lemma phase_zero (p : R3) : phase p 0 = 1 := by simp [phase]
lemma phase_add (p : R3) (z w : TubePoint) : phase p (z+w) = phase p z * phase p w := by
  unfold phase
  rw [← Complex.exp_add]
  simp only [Pi.add_apply]
  congr 1
  ring

lemma phase_real (p x : R3) : phase p (realPt x) =
    Complex.exp ((pairing p x : ℂ)*Complex.I) := by simp [phase,realPt,pairing]

lemma phase_norm (p : R3) (z : TubePoint) : ‖phase p z‖ = Real.exp (-pairing p (imag z)) := by
  rw [phase,Complex.norm_exp]
  simp [pairing,imag]

lemma phase_bound (hp : x ∈ forward) (hz : z ∈ closedUpper) : ‖phase x z‖ ≤ 1 := by
  rw [phase_norm,Real.exp_le_one_iff,neg_nonpos]
  exact pair_pos hp hz

@[fun_prop] lemma continuous_phase (z : TubePoint) : Continuous (fun p => phase p z) := by
  unfold phase
  fun_prop

@[fun_prop] lemma continuous_phase_right (p : R3) : Continuous (phase p) := by
  unfold phase
  fun_prop

end
end ConformalQFT.Spacetime.Wick
