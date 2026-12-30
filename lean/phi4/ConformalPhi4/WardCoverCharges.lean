import ConformalPhi4.WardMobileFill

/-! The scalar correction is a sum over individual intersection
restrictions. Its absolute cost is charged to the even input, since
different scalar coefficients can have different signs. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hy : y.lev = 0)
    (W : MobileStep A g m C B k y X j (sourceBound U.src T))
    (hT : 0 ≤ T) {s δ : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht : mass j ≤ T*s)
open Anchored
open PairPlan (component)

variable {a d c e b₀ : ℝ}

lemma Charges.same_only {u : A.RealV} (ha : 0 ≤ a) (hs : 0 ≤ s) (hb : 0 ≤ b₀)
    (hp : Parity A (PairPlan.sign odd) u.val.val) (hu : Anchored.size u.val ≤ a*e) :
    Charges odd s a d c b₀ e u := by
  constructor
  · refine ((PairPlan.component_size _ _).trans hu).trans ?_
    linarith only [show 0 ≤ a*|d| by positivity,show 0 ≤ a*(s*b₀) by positivity,
      show 0 ≤ a*(s^2*|c|) by positivity]
  rw [pure_cross hp,map_zero]
  positivity

lemma sum_same (S : Finset (Finset Blk)) (u : Finset Blk → A.RealV)
    (α : Finset Blk → ℝ) (hp : ∀ Y ∈ S, Parity A (PairPlan.sign odd) (u Y).val.val)
    (hu : ∀ Y ∈ S, Anchored.size (u Y).val ≤ a) :
    let z := ∑ Y ∈ S, α Y • u Y
    Parity A (PairPlan.sign odd) z.val.val ∧ Anchored.size z.val ≤ (∑ Y ∈ S, |α Y|)*a := by
  intro z
  constructor
  · intro Z φ
    simp only [z,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,
      Finset.mul_sum,Complex.real_smul]
    refine sum_congr rfl fun Y hY => ?_
    rw [hp Y hY]; ring
  have h := CoverUnits.sum_size (Anchored.size (y := Δ₀)) S
    (fun Y => (u Y).val) (fun _ => 0) α
  simp only [smul_zero,sum_const_zero,sub_zero] at h
  simp only [z,Submodule.coe_sum,Submodule.coe_smul_of_tower,sum_mul]
  exact h.trans (sum_le_sum fun Y hY => mul_le_mul_of_nonneg_left (hu Y hY) (abs_nonneg _))

variable (E : Operators A g m C B k Δ₀)
  (hg : δ = 0 ∨ BlockGap {parentMark P.L y} {Δ₀} δ)
  {v : A.RealV} (hv : Parity A (PairPlan.sign odd) v.val.val)

def collectedSum (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (w : A.V y) (u : Data A) :=
  ∑ Y ∈ Flow.sm P.L y, A.movingCoeff g m k false w Y •
    contact A g m (k+1) (nextRegion P.L Y) u

include G hy hg hv hs in
theorem cover_charges (w : A.V y) (c d : ℝ) :
    ∃ z : A.RealV, z.val.val = collectedSum A g m k w (E.free v.val).val ∧
      Charges odd s (movingPrice P * coverRate P C * (2:ℝ)^(-δ/2) * Anchored.size v.val) d c
        (Anchored.size w) (Anchored.size (Anchored.even w)) z := by
  choose! u he hp hb using fun Y hY => cover_fill G hy E hg hv (Y := Y) hY
  let α := A.movingCoeff g m k false w
  have h₁ := sum_same (Flow.sm P.L y) u α hp hb
  have hh := movingPrice_pos P
  have hc := coverRate_pos P G.cp
  have hv' := apply_nonneg Anchored.size v.val
  refine ⟨∑ Y ∈ Flow.sm P.L y, α Y • u Y,?_,
    Charges.same_only (by positivity) hs (apply_nonneg _ _) h₁.1 (h₁.2.trans ?_)⟩
  · simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,collectedSum]
    exact sum_congr rfl fun Y hY => by rw [he Y hY]
  refine (mul_le_mul_of_nonneg_right (CoverUnits.total_scalar F.critical F.small hy w k)
    (by positivity : 0 ≤ coverRate P C * (2:ℝ)^(-δ/2) * Anchored.size v.val)).trans_eq ?_
  ring

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
