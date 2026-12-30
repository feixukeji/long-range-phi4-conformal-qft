import ConformalPhi4.WardTwoRuns
import ConformalPhi4.WardContactScale

/-! Reduction of the response to a compactly supported integral to
one scalar multiple of a point response. The multiplier is bounded
uniformly over the absolute position and both cutoffs. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {a : ℝ} (hy : y.lev = 0)
  {u : RealAt A y} (hp : Parity A (PairPlan.sign odd) u.val.val) (hs : Spare u.val a)

def shellMass (D : DCutoff) := ∫ t, |(D.shell : E3 → ℝ) t|

lemma shellMass_nn (D : DCutoff) : 0 ≤ shellMass D :=
  integral_nonneg fun _ => abs_nonneg _

lemma weighted_kernel (D : DCutoff) (z : E3) :
    Integrable (fun y => |D.u (euclid (z-y))|) ∧
    (∫ y, |D.u (euclid (z-y))|) = shellMass D := by
  have hi : Integrable (fun t => |(D.shell : E3 → ℝ) t|) :=
    ((sm_cont D.shell).integrable_of_hasCompactSupport D.shell_compact).abs
  simp only [← D.shell_eq]
  exact ⟨hi.comp_sub_left z,integral_sub_left_eq_self (fun t => |(D.shell : E3 → ℝ) t|) volume z⟩

def paired (D : DCutoff) (z : E3) (q : R3 → ℝ) :=
  ∫ y, D.u (euclid (z-y)) * q (euclid (z-y))

lemma paired_choice (D : DCutoff) (z : E3) (q : R3 → ℝ) (p : ℝ) :
    let Y := p + 1/2 * paired D z q
    |Y| ≤ (2+shellMass D)*|p| ∨
      ∃ t : R3, ‖t‖ < 1 ∧ |Y| ≤ (2+shellMass D)*|q t| := by
  intro Y
  have hm := shellMass_nn D
  let L := 2+shellMass D
  have hL : 0 < L := by unfold L; positivity
  by_cases hp : |Y| ≤ L*|p|
  · exact .inl hp
  right
  by_contra! hn
  have hq : ∀ y, ‖D.u (euclid (z-y)) * q (euclid (z-y))‖ ≤ |D.u (euclid (z-y))| * (|Y|/L) := by
    intro y
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases lt_or_ge ‖euclid (z-y)‖ 1 with h|h
    · exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mpr
        (by rw [mul_comm]; exact (hn _ h).le)) (abs_nonneg _)
    rw [D.u_support _ h,abs_zero,zero_mul,zero_mul]
  obtain ⟨hi,he⟩ := weighted_kernel D z
  have hb : |paired D z q| ≤ shellMass D * (|Y|/L) := by
    have h := norm_integral_le_of_norm_le (hi.mul_const (|Y|/L)) (Eventually.of_forall hq)
    rw [integral_mul_const,he,Real.norm_eq_abs] at h
    exact h
  have hh : |paired D z q| * L ≤ shellMass D * |Y| := by
    rw [← le_div_iff₀ hL,mul_div_assoc]; exact hb
  have h₁ : |Y| ≤ |p| + 1/2 * |paired D z q| := by
    simpa only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] using abs_add_le p (1/2 * paired D z q)
  have h₂ := mul_le_mul_of_nonneg_right h₁ hL.le
  have h₃ : |p| * L < |Y| := by rw [mul_comm]; exact lt_of_not_ge hp
  unfold L at hh h₂ h₃
  linarith only [hh,h₂,h₃,abs_nonneg Y,mul_nonneg hm (abs_nonneg Y)]

def defectResponse (A : D.Dynamics P ε) (g m : ℝ) (r : ℕ) (f : Test) (n l : ℕ) (x : R3) :=
  evenPoint A g m r f n l x + 1/2 * paired D ((P.L:ℝ)^n • x.ofLp)
    (fun t => pairPoint A g m r f t n l x)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
