import ConformalPhi4.WardMobilePieces

/-! Exact comparisons needed from a finite-volume realization when
the source is located at a moving region. No constants enter these
identities. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk} (hy : y.lev = 0)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (hj : Located X j) {a : ℝ}

def mobilePair (A : D.Dynamics P ε) (g m : ℝ) (k l : ℕ) (j : E3 → ℝ) (u v : Data A) :=
  (pairRead A g m k l j u v).re

def mobileSingle (A : D.Dynamics P ε) (g m : ℝ) (k l : ℕ) (j : E3 → ℝ) (X : Finset Blk)
    (v : Data A) :=
  mobilePair A g m k l j (unitMark A g m k X) v +
    finalValue A g m k l j (contact A g m k X v)

def mobileZ (A : D.Dynamics P ε) (g m : ℝ) (k l : ℕ) (j : E3 → ℝ) (X : Finset Blk) :=
  finalValue A g m k l j (unitMark A g m k X)

structure MobileLaws (A : D.Dynamics P ε) (g m : ℝ) : Prop where
  unit : ∀ k l j X Y, IsPoly P.L 0 X → IsPoly P.L 0 Y → Located X j → Located Y j →
    mobileZ A g m k l j X = mobileZ A g m k l j Y
  single : ∀ k l j X Y, IsPoly P.L 0 X → IsPoly P.L 0 Y → Located X j → Located Y j →
    ∀ v : A.RealV, mobileSingle A g m k l j X v.val.val = mobileSingle A g m k l j Y v.val.val
  preserve : ∀ k l j X, IsPoly P.L 0 X → Located (nextRegion P.L X) j →
    finalValue A g m (k+1) l j (shellImage A g m k 0 (unitMark A g m k X)) =
      mobileZ A g m (k+1) l j (nextRegion P.L X)
  swap : ∀ k l j X, IsPoly P.L 0 X → Located (nextRegion P.L X) j → ∀ v : A.RealV,
    let z := unitMark A g m k X
    let u := shellImage A g m k 0 v.val.val
    let r := finalValue A g m (k+1) l j
    mobilePair A g m (k+1) l j (shellImage A g m k 0 z) u +
      (r (toFineLayer P.L (merge A g m k 0 z v.val.val)) +
       r (shellImage A g m k 0 (contact A g m k X v.val.val))) =
      mobileSingle A g m (k+1) l j (nextRegion P.L X) u

variable (H : MobileLaws A g m)

include G H hX in
theorem MobileLaws.last (k : ℕ) (j : E3 → ℝ) (v : A.RealV) (hv : Spare v.val a) :
    mobileZ A g m k 0 j X = 1 ∧ mobileSingle A g m k 0 j X v.val.val = readReal g m k v := by
  have hc := Wick.single_poly P.L (show Δ₀.lev = 0 from rfl)
  have h₁ := H.unit k 0 0 X {Δ₀} hX hc (located_zero _) (located_zero _)
  have h₂ := H.single k 0 0 X {Δ₀} hX hc (located_zero _) (located_zero _) v
  have h₃ := F.end_unit G.links.input G.cuts k 0
  have h₄ := F.end_single G.endSmall G.links.limits rfl k 0 v hv
  rw [result,F.unit_data] at h₃
  rw [singleValue,pairValue,F.unit_data] at h₄
  exact ⟨h₁.trans h₃,h₂.trans h₄⟩

lemma located_subset (h : X ⊆ Y) (hj : Located X j) : Located Y j := by
  refine ⟨hj.1,fun z hz => ?_⟩
  obtain ⟨u,hu,ht⟩ := hj.2 z hz
  exact ⟨u,h hu,ht⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
