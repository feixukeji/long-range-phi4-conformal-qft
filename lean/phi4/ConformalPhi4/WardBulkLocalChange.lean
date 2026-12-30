import ConformalPhi4.WardBulkJetProduct
import ConformalPhi4.WardActivityQ

/-! Exact differentiation of the uncovered weight and the quadratic
activity, with the kernel coordinate frozen. -/
open Filter Topology Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Tiling Classical Flow Flow.FC
set_option maxHeartbeats 1600000
variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X
variable (B : TraceBound σ hσ X) (g m a b : ℂ) (C : E3 → ℝ) (w : WeightedKernels)

open private potential_add from ConformalPhi4.BMSPotentialUpdate

lemma potential_scale (z : ℂ) (c : ℝ) (φ : V) :
    potential Set.univ (z*a) (z*b) c φ = z * potential Set.univ a b c φ := by
  unfold potential
  simp only [mul_sum,← integral_const_mul,mul_add,mul_assoc]

def cellFactor (g m : ℂ) (c : ℝ) (φ : V) := Complex.exp (-potential Set.univ g m c φ)

def cellChange (g m a b : ℂ) (c : ℝ) (φ : V) :=
  cellFactor g m c φ * (-potential Set.univ a b c φ)

def qFactor (L : ℕ) (g m : ℂ) (C : E3 → ℝ) (w : WeightedKernels) (φ : V) :=
  localQ L 0 g C w φ * cellFactor g m (C 0) φ

def qChange (L : ℕ) (g m a b : ℂ) (C : E3 → ℝ) (w : WeightedKernels) (φ : V) :=
  (2*g*a * localQ L 0 1 C w φ) * cellFactor g m (C 0) φ +
    localQ L 0 g C w φ * cellChange g m a b (C 0) φ

include B in
theorem cell_change (c : ℝ) :
    JetChange 9 (fun z => cellFactor (hσ := hσ) (X := X) (g+z*a) (m+z*b) c)
      (cellChange g m a b c) := by
  let U := fun φ : V => -potential Set.univ g m c φ
  let W := fun φ : V => -potential Set.univ a b c φ
  have hu : ContDiff ℝ 9 U := (B.potential_regular MeasurableSet.univ g m c).neg.fixed.smooth 0
  have hw : ContDiff ℝ 9 W := (B.potential_regular MeasurableSet.univ a b c).neg.fixed.smooth 0
  have h₁ := JetChange.scalar (E := V) (n := 9) differentiable_id (hasDerivAt_id (0:ℂ))
  have h := ((JetChange.fixed hu).add (h₁.mul (.fixed hw))).exp
  have he : (fun z => cellFactor (hσ := hσ) (X := X) (g+z*a) (m+z*b) c) =
      fun z φ => Complex.exp (U φ + z*W φ) := by
    funext z φ
    rw [cellFactor,← potential_add,potential_scale,neg_add,mul_neg]
  rw [he]
  simpa only [id_eq,zero_mul,mul_zero,add_zero,zero_add,one_mul] using! h

lemma q_scale (φ : V) : localQ L 0 g C w φ = g^2 * localQ L 0 1 C w φ := by
  unfold localQ
  split <;> simp

variable (hq : Regular (localQ (hσ := hσ) (X := X) L 0 1 C w))
include B hq in
theorem q_change :
    JetChange 9 (fun z => qFactor (hσ := hσ) (X := X) L (g+z*a) (m+z*b) C w)
      (qChange L g m a b C w) := by
  have he : (fun z => qFactor (hσ := hσ) (X := X) L (g+z*a) (m+z*b) C w) =
      fun z φ => ((g+z*a)^2 * localQ L 0 1 C w φ) * cellFactor (g+z*a) (m+z*b) (C 0) φ := by
    funext z φ; rw [qFactor,q_scale (g+z*a)]
  have hd : HasDerivAt (fun z : ℂ => (g+z*a)^2) (2*g*a) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℂ)).mul_const a).const_add g).pow 2
  have h₁ := JetChange.scalar (E := V) (n := 9) (by fun_prop) hd
  have h := (h₁.mul (.fixed (hq.fixed.smooth 0))).mul (cell_change B g m a b (C 0))
  have he' : qChange (hσ := hσ) (X := X) L g m a b C w =
      fun φ => (2*g*a * localQ L 0 1 C w φ) * cellFactor g m (C 0) φ +
        (g^2 * localQ L 0 1 C w φ) * cellChange g m a b (C 0) φ := by
    funext φ; rw [qChange,q_scale g]
  rw [he,he']
  simpa only [zero_mul,mul_zero,add_zero,zero_add] using h

end
end ConformalPhi4.BMS
