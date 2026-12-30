import ConformalPhi4.WardBulkRead
import ConformalPhi4.WardSampleFamily

/-! Actual linear block responses in a fixed background, centered by
translation. The same radius is used at all observation times. -/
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
open MobileSource Dichotomy
variable {F} (G : Context F U) (floor : MobileFloor A g m)

structure TestBox (f : Test) where
  R : ℝ
  M : ℝ
  r : ℕ
  bounded : BoundedTest R M f
  radius : R + 2 ≤ (r:ℝ)

def chooseBox (f : Test) (hf : HasCompactSupport f) : TestBox f := by
  apply Classical.choice
  obtain ⟨R,M,h⟩ := boundedTest_of_compact hf
  obtain ⟨r,hr⟩ := exists_nat_ge (R+2)
  exact ⟨⟨R,M,r,h,hr⟩⟩

def LinearRead (A : D.Dynamics P ε) (g m : ℝ) : Prop :=
  ∀ {f : Test} (hf : HasCompactSupport f) {x : R3} {r : ℕ}, Encloses (boxAt x r) f →
  ∀ n l (u v : A.RealV) (c : ℝ),
    reading A g m n l r x f (u+c • v) =
      reading A g m n l r x f u + c * reading A g m n l r x f v

variable (lin : LinearRead A g m)

def atSourcePoint (A : D.Dynamics P ε) (g m : ℝ) (lin : LinearRead A g m)
    (n l : ℕ) (f : Test) (b : TestBox f) (x : R3) : A.RealV →ₗ[ℝ] ℝ :=
  let j := recenter f b.bounded.compact x
  let h := recenter_test b.bounded x
  let p := lin h.bounded.compact (h.encloses b.radius) n l
  let q := reading A g m n l b.r (-x) j
  { toFun := q
    map_add' u v := by simpa only [one_smul,one_mul] using p u v 1
    map_smul' c v := by
      have h₀ : q 0 = 0 := by
        have he : q 0 = q 0 + q 0 := by simpa only [one_smul,zero_add,one_mul] using p 0 0 1
        linarith
      change q (c • v) = c * q v
      have he : q (0+c • v) = q 0 + c*q v := p 0 v c
      rwa [zero_add,h₀,zero_add] at he }

def blockResponse (F : Frame A g m C B) (lin : LinearRead A g m)
    (n l : ℕ) (f : Test) (z : Fin 3 → ℤ) : A.Tangent →ₗ[ℝ] ℝ :=
  if hf : HasCompactSupport f then
    (atSourcePoint A g m lin n l f (chooseBox f hf) (gridPoint z)).comp
      (F.critical.blockMark F.small F.units (show Δ₀.lev = 0 from rfl) n)
  else 0

lemma blockResponse_eq (n l : ℕ) (hf : HasCompactSupport f) (z : Fin 3 → ℤ) (u : A.Tangent) :
    F.blockResponse lin n l f z u =
      reading A g m n l (chooseBox f hf).r (-(gridPoint z)) (recenter f hf (gridPoint z))
        (F.critical.blockMark F.small F.units rfl n u) := by
  unfold blockResponse
  rw [dif_pos hf]
  rfl

include G floor in
theorem Context.majorant (l : ℕ) (f : Test) (hf : HasCompactSupport f) :
    ∃ w : (Fin 3 → ℤ) → ℝ, Summable w ∧ ∀ n z u,
      |F.blockResponse lin n l f z u| ≤ w z * ‖u‖ := by
  let b := chooseBox f hf
  let T := mass (f ∘ euclid)
  let d := fixedPrice D U C b.R b.M T b.r l
  refine ⟨fun z => d * Abstract.reach P.L ‖gridPoint z‖ l * (10*markCost A),
    ((grid_reach P l).mul_left d).mul_right _,fun n z u => ?_⟩
  rw [blockResponse_eq lin n l hf]
  let v := F.critical.blockMark F.small F.units (show Δ₀.lev = 0 from rfl) n u
  have h₁ := G.fixed_read b.radius (le_rfl : mass (f ∘ euclid) ≤ T) b.bounded floor n l (gridPoint z) v
  have h₂ : Anchored.size v.val ≤ (10*markCost A) * ‖u‖ :=
    (F.critical.blockMark_eq F.small F.units rfl n u).2
  have hd : 0 < d := fixedPrice_pos D U b.R b.M T b.r l G.cp
  have hr : 0 ≤ Abstract.reach P.L ‖gridPoint z‖ l := by unfold Abstract.reach; positivity
  rw [mul_assoc (d * _)]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hd.le hr))

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
