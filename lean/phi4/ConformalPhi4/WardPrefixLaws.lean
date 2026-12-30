import ConformalPhi4.WardUnitLaws
import ConformalPhi4.WardInitialPoint

/-! The same volume comparisons during the finite prefix. Here the
support of the source can still occupy more than one block. -/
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
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
open BoxStep
variable {l : ℕ} {K₀ K₂ : ℝ} (ops : LinearSteps A g m K₀ K₂ C B)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (hε : EndPoint.Small P ε) (hl : Limits A g m) (hy : y.lev = 0)

structure PrefixLaws (A : D.Dynamics P ε) (g m : ℝ) : Prop where
  shift : ∀ n l r (f : Test), HasCompactSupport f → Encloses (blocks r) f →
    ∀ y : Blk, y.lev = 0 → ∀ v : A.V y,
    pairRead A g m n l (f ∘ euclid) (seed A g m n r f) (translate A (offset A n f) v.val) =
      pairRead A g m n l (f ∘ euclid) (seed A g m n r f) v.val
  collect : ∀ n l (B₀ : Finset Blk) j, Located B₀ j → ∀ u : Family A,
    Volume.Input A P.κ B₀ u → ∀ y : Blk, y.lev = 0 →
    (pairRead A g m n l j (values u) (unitMark A g m n {y})).re +
      finalValue A g m n l j (contact A g m n {y} (values u)) =
      finalValue A g m n l j (values u)
  touch : ∀ n l (B₀ : Finset Blk) j, Located B₀ j → ∀ u : Family A,
    Volume.Input A (2*P.κ) B₀ u → ∀ x ∈ B₀, ∀ y : Blk, y.lev = 0 → Tch P.L x y →
    ∀ v : A.V y, pairRead A g m n l j (values u) v.val = 0

lemma central_next {r : ℕ} (h : r ≤ i) (P : Plan N) {f : Test} (hf : HasCompactSupport f)
    (hr : Encloses (blocks r) f) (Δ : ℝ) :
    Located {Δ₀} (sourceAt P.L Δ (f ∘ euclid) i) := by
  have hj := located_iterate (hr.located hf) P.odd Δ i
  rwa [centered P h] at hj

include F hu in
theorem prefix_input {R M : ℝ} {r : ℕ} {f : Test}
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    (n i : ℕ) (hi : i < r+1) :
    let q := Initial.run A g m n r f i
    let t := prefixPrice D U M T r
    RealData q ∧ (∃ u : Family A, values u = q ∧
      Volume.Input A (2*P.κ) (regionAt P.L (blocks r) i) u) ∧
    Volume.large A 0 0 (2*P.κ) q ≤ ENNReal.ofReal t := by
  intro q t
  obtain ⟨hq,⟨u,he,hv⟩,ha,_⟩ := F.prefix_bounds hu hf hr ht n i hi
  have hκ : (if i = 0 then 2*P.κ else P.κ) = P.κ ∨
      (if i = 0 then 2*P.κ else P.κ) = 2*P.κ := by split <;> simp
  exact ⟨hq,⟨u,he,hv.double hκ⟩,(large_double hκ).trans ha⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
