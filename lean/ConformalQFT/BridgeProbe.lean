import ConformalQFT.BridgeStays
import ConformalQFT.BridgeGas
import ConformalPhi4.UV.Prefix.Tuned

/-! Two local translations suffice to detect the mass. The test profile
is fixed while ε varies. Both compared insertions are evaluated with
the same remaining Wick variance. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
set_option Elab.async false

lemma log_norm {z : ℂ} {r e : ℝ} (hs : e ≤ 1/2)
    (h : ‖z / (Real.exp r : ℂ) - 1‖ ≤ e) : |Real.log ‖z‖ - r| ≤ 2*e := by
  have h₁ := (abs_norm_sub_norm_le _ _).trans h
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,norm_one] at h₁
  have hp : 0 < ‖z‖ := by
    have h₂ : 0 < ‖z‖ / Real.exp r := by linarith [(abs_le.mp h₁).1]
    simpa only [zero_mul] using (lt_div_iff₀ (Real.exp_pos r)).mp h₂
  have h₂ := Volume.log_relative one_pos hp hs (r := r) (by
    rw [Complex.ofReal_one,div_one,← Complex.ofReal_div,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h₁)
  simpa only [Real.log_one,sub_zero] using h₂

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} (P : Plan N) (U : DCutoff)

def testCost := max N.K₁ (max (2*UV.errorPrice U P 1) (2*UV.errorPrice U P 2))
def probeFloor := min (UV.powerInt U 2) (UV.powerInt U 4)
def testMass :=
  (6*testCost P U+3)*(testCost P U/probeFloor U) + moveCost P P.C

def Narrow (ε : ℝ) :=
  (P.K+P.C)*ε^2 ≤ 1/8*ε^(3/2:ℝ) ∧ moveCost P P.C * ε^2 ≤ 1/4*ε^(2-1/64:ℝ) ∧
  moveCost P (testMass P U) * ε^2 ≤ 1/4*ε^(2-1/64:ℝ) ∧ testCost P U * ε^2 ≤ 1

theorem narrow : ∀ᶠ ε in 𝓝[>] (0:ℝ), Narrow P U ε := by
  have h := eventually_power_le (P.K+P.C) (by norm_num : (0:ℝ) < 1/8)
    (by norm_num : (3/2:ℝ) < 2)
  have h' := eventually_power_le (testCost P U) one_pos (by norm_num : (0:ℝ) < 2)
  filter_upwards [h,UV.small_mass (moveCost P P.C),UV.small_mass (moveCost P (testMass P U)),h']
    with ε h₁ h₂ h₃ h₄
  rw [Real.rpow_two] at h₁
  rw [Real.rpow_two,Real.rpow_zero,mul_one] at h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

variable {P U} {D : DCutoff} {ε b m : ℝ} (A : D.Dynamics P ε)
    {I J : A.S.rg.Shell} {x : ℕ → A.S.rg.Point}

def Measured (y : A.S.rg.Point) (U : DCutoff) (Z : ℝ → ℂ) :=
  ∀ t : ℝ, t = 1 ∨ t = 2 →
    ‖Z t / (Real.exp (probeChange A y U t) : ℂ) - 1‖ ≤ UV.errorPrice U P t * ε^2

lemma measured_log {y : A.S.rg.Point} {Z : ℝ → ℂ} (hs : Narrow P U ε)
    (h : Measured A y U Z) (t : ℝ) (ht : t = 1 ∨ t = 2) :
    |Real.log ‖Z t‖ - probeChange A y U t| ≤ testCost P U * ε^2 := by
  have hp : 2*UV.errorPrice U P t ≤ testCost P U := by
    rcases ht with rfl|rfl
    · exact (le_max_left ..).trans (le_max_right ..)
    exact (le_max_right ..).trans (le_max_right ..)
  have he := mul_le_mul_of_nonneg_right hp (sq_nonneg ε)
  exact (log_norm (by linarith only [he,hs.2.2.2]) (h t ht)).trans (by linarith only [he])

theorem measured_mass (hu : ∃ x, U.g x ≠ 0) (hs : Narrow P U ε)
    (h : Start A I b m x) {n : ℕ} {y : A.S.rg.Point}
    (hz : ∃ Z, Measured A y U Z ∧ Measured A (J.flow.f (x n)) U Z) :
    |y.2.1| ≤ testMass P U * ε^2 := by
  obtain ⟨Z,h₁,h₂⟩ := hz
  let c := A.J.D.cov.C 0
  have hc : |c| ≤ N.K₁ := by
    have hd := A.J.cp_bound
    change |(A.J.D.Cp:E3 → ℝ) 0| ≤ N.K₁ at hd
    rwa [A.next] at hd
  have ht : UV.TwoTests ε (testCost P U) (probeFloor U) (A.S.rg.gbar+y.1) y.2.1
      (A.S.rg.gbar+(J.flow.f (x n)).1) (J.flow.f (x n)).2.1 :=
    ⟨c,UV.powerInt U 2,UV.powerInt U 4,fun t => Real.log ‖Z t‖,hc.trans (le_max_left ..),
      min_le_left ..,min_le_right ..,fun t h' => ⟨measured_log A hs h₁ t h',measured_log A hs h₂ t h'⟩⟩
  have hp : 0 < probeFloor U := lt_min (UV.powerInt_pos hu (by decide)) (UV.powerInt_pos hu (by decide))
  have hh := (ht.separate hp (N.kp.le.trans (le_max_left ..))).2
  have hm := move_mass A J ((h.2.1 n).1.trans (by norm_num)) (h.2.2 n).2
  rw [testMass,add_mul]
  simpa only [sub_zero] using (abs_sub_le _ _ 0).trans (add_le_add hh (by simpa only [sub_zero] using hm))

theorem stay_of_measurements (hu : ∃ x, U.g x ≠ 0) (hs : Narrow P U ε)
    (h : Start A I b m x)
    (hz : ∀ n, (∀ i ≤ n, A.S.rg.size (earlyPath A J x i) ≤ 1/4) →
      ∃ Z, Measured A (earlyPath A J x n) U Z ∧ Measured A (J.flow.f (x n)) U Z) :
    A.stays (J.flow.f (x 0)) := by
  exact stay A (switch_size A J h hs.1 hs.2.1 0) hs.2.2.1
    (fun n hn => measured_mass A (J := J) (n := n) hu hs h (hz n hn))

end
end ConformalQFT.Lattice.Bridge
