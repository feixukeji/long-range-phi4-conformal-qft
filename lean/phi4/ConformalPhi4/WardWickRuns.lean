import ConformalPhi4.WardPointWick

/-! Contact runs from the genuine one-block Wick marks. This bound
uses the full one-step norm and is useful for fixed depths. -/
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

def insertionValue (A : D.Dynamics P ε) (g m : ℝ) (n l r : ℕ) (f : Test) (v : Data A) :=
  let u := propagate A g m 0 0 v n
  let j := f ∘ euclid
  let H := offset A n f
  let Y := (pairRead A g m n l j (seed A g m n r f) (translate A H u)).re +
    finalValue A g m n l j (translate A H (contact A g m n (blocks r) u))
  Y / SourcePath.den A g m n l r f - finalValue A g m n l 0 u

lemma response_eq {v : Data A} {u : A.V y} (h : u.val = propagate A g m 0 0 v n)
    (l r : ℕ) (f : Test) :
    insertionValue A g m n l r f v = response A g m n l r f u := by
  simp only [insertionValue,response,numerator,firstJoin,h]

include G in
theorem Context.raw_runs (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
    {v : ℕ → R3 → Data A} (ha : 0 ≤ a)
    (hv : ∀ n (x : R3), ∃ u : RealAt A (bareAnchor P.L n x), u.val.val = v n x ∧
      Parity A (PairPlan.sign odd) u.val.val ∧ Spare u.val a) :
    Abstract.Runs P.L (scalingDimension ε) odd (fun i => rawRate C ^ i)
      (fun n l x => insertionValue A g m n l r f (v n x)) := by
  refine G.runs zero_le_one hf hr odd _ ha _ (fun n x => ?_)
  obtain ⟨u,hu,hp,hs⟩ := hv n x
  obtain ⟨V,he,h₀⟩ := G.marched (y := bareAnchor P.L n x) rfl hp hs n
  refine ⟨_,scaled_cube P.odd (bare_cube P.L n x),V,h₀,fun l => ?_⟩
  rw [hu] at he
  exact response_eq he l r f

include G in
theorem Context.wick_runs (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (j : Wick.Power) :
    Abstract.Runs P.L (scalingDimension ε) (isOdd j) (fun i => rawRate C ^ i)
      (fun n l x => insertionValue A g m n l r f (bareWick A g m j n x)) :=
  G.raw_runs hf hr (wickPrice_pos A j).le (F.bare_wick j)

include G in
theorem Context.wick_family (f : Test) (hf : HasCompactSupport f) :
    ∃ r : ℕ, Encloses (blocks r) f ∧ ∀ j : Wick.Power,
      Abstract.Runs P.L (scalingDimension ε) (isOdd j) (fun i => rawRate C ^ i)
        (fun n l x => insertionValue A g m n l r f (bareWick A g m j n x)) := by
  obtain ⟨R,M,h⟩ := boundedTest_of_compact hf
  obtain ⟨r,hr⟩ := exists_nat_gt (R+2)
  exact ⟨r,encloses_blocks hr.le h.1,G.wick_runs h hr.le⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
