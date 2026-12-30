import ConformalPhi4.WardPointMarch

/-! A uniform input bound for W₁, W₂ and W₄, with the point in
any closed cube, including points on the boundary. -/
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

lemma spare_single {v : A.V y} (hy : y.lev = 0)
    (h : ∀ X, X ≠ {y} → v.val X = fun _ => 0) : Spare v (2*Anchored.size v) := by
  let q := fun X => fieldNorm A.S.rg.h P.κ (v.val X)
  have h₁ := Fill.rooted (L := P.L) (x := y) 0 q {{y}} (by
    intro X hx; rw [mem_singleton] at hx; subst X
    exact ⟨Wick.single_poly _ hy,mem_singleton_self _⟩)
  rw [sum_singleton] at h₁
  have h₂ := Wick.single_cost (L := P.L) (i := 0) (p := 1) (h := A.S.rg.h) (k := some P.κ)
    (F := v.val) (y := y) (fun X _ => h X)
  have he : polymerWeight P.L 1 {y} = 2 * polymerWeight P.L 0 {y} := by
    simp [polymerWeight,ENNReal.ofReal_mul]
  rw [he,mul_assoc] at h₂
  refine ⟨mul_nonneg zero_le_two (apply_nonneg _ _),?_⟩
  rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat,Anchored.size_eq]
  exact h₂.trans (mul_le_mul_of_nonneg_left h₁ zero_le)

def isOdd : Wick.Power → Bool
  | .linear => true
  | .square | .fourth => false

def wickPrice (P : Plan N) (ε : ℝ) (j : Wick.Power) := 2 * (vectorH P j / ε)

lemma wickPrice_pos (A : D.Dynamics P ε) (j : Wick.Power) : 0 < wickPrice P ε j :=
  mul_pos zero_lt_two (div_pos (vector_pos P j).1 A.S.small.range.1)

include F in
theorem wick_spare (hy : y.lev = 0) {z : E3} (hz : z ∈ cube y.pos) (j : Wick.Power) (n : ℕ) :
    ∃ v : RealAt A y, v.val.val = wickData A g m n y z j ∧
      Parity A (PairPlan.sign (isOdd j)) v.val.val ∧ Spare v.val (wickPrice P ε j) := by
  obtain ⟨v,hv,hf,_⟩ := F.critical.wick_input F.small.1.1 j hy hz n
  have hr : RealData v.val := by rw [hv]; exact wick_real _ _ _ _ _ _ _
  have hp : Parity A (PairPlan.sign (isOdd j)) v.val := by
    rw [hv]
    intro X φ
    rw [wickData,Wick.parity y hz,Complex.real_smul]
    cases j <;> simp [PairPlan.sign,isOdd,Wick.Power.sign]
  have hb : Anchored.size v ≤ vectorH P j / ε := by
    rw [le_div_iff₀ A.S.small.range.1,mul_comm]; exact hf
  refine ⟨⟨v,hr⟩,hv,hp,(spare_single hy (v := v) ?_).mono (mul_le_mul_of_nonneg_left hb zero_le_two)⟩
  intro X hX
  rw [hv,wickData,Wick.off hX]

def bareAnchor (L n : ℕ) (x : R3) := Blk.mk 0 (nearest ((L:ℝ)^n • x))

lemma bare_cube (L n : ℕ) (x : R3) :
    (L:ℝ)^n • x.ofLp ∈ cube (bareAnchor L n x).pos :=
  mem_cube.mpr fun i => nearest_bound ((L:ℝ)^n • x) i

def bareWick (A : D.Dynamics P ε) (g m : ℝ) (j : Wick.Power) (n : ℕ) (x : R3) :=
  wickData A g m 0 (bareAnchor P.L n x) ((P.L:ℝ)^n • x.ofLp) j

include F in
theorem bare_wick (j : Wick.Power) (n : ℕ) (x : R3) :
    ∃ v : RealAt A (bareAnchor P.L n x), v.val.val = bareWick A g m j n x ∧
      Parity A (PairPlan.sign (isOdd j)) v.val.val ∧ Spare v.val (wickPrice P ε j) :=
  F.wick_spare rfl (bare_cube P.L n x) j 0

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
