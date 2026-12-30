import ConformalPhi4.WardPairSplit
import ConformalPhi4.WardJoinedTerminal
import ConformalPhi4.Abstract.Contact

/-! Bounds on the two projections of an actual mark imply all six
charges for its remaining source integrations. -/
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
open PairPlan (component)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {odd : Bool} {w d a b e : ℝ}

structure Charges (odd : Bool) (s w d a b e : ℝ) (v : A.RealV) : Prop where
  same : Anchored.size (component odd v.val) ≤
    w * |d| + w * e + w * (s*b) + w * (s^2*|a|)
  cross : Anchored.size (component (!odd) v.val) ≤ w*b + w*(s*|a|)

namespace Charges
variable {s w' : ℝ} {u v : A.RealV}

lemma add (h₁ : Charges odd s w d a b e u) (h₂ : Charges odd s w' d a b e v) :
    Charges odd s (w+w') d a b e (u+v) := by
  constructor
  · simp only [Submodule.coe_add,PairPlan.component_add]
    exact (map_add_le_add Anchored.size _ _).trans
      ((add_le_add h₁.same h₂.same).trans (by apply le_of_eq; ring))
  · simp only [Submodule.coe_add,PairPlan.component_add]
    exact (map_add_le_add Anchored.size _ _).trans
      ((add_le_add h₁.cross h₂.cross).trans (by apply le_of_eq; ring))

lemma mono (h₁ : Charges odd s w d a b e u) (hs' : 0 ≤ s) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hw : w ≤ w') : Charges odd s w' d a b e u := by
  constructor
  · exact h₁.same.trans (by gcongr)
  · exact h₁.cross.trans (by gcongr)

lemma neg (h₁ : Charges odd s w d a b e u) : Charges odd s w d a b e (-u) := by
  have he (q : Bool) : component q (-u).val = -component q u.val := by
    cases q
    · exact map_neg Anchored.even u.val
    · change -u.val - Anchored.even (-u.val) = -(u.val-Anchored.even u.val)
      rw [map_neg]; abel
  exact ⟨by rw [he,map_neg_eq_map]; exact h₁.same,by rw [he,map_neg_eq_map]; exact h₁.cross⟩

include F I cuts h room hu hs hT hK in
theorem pieces (hj : Ward1.BC j) (ht : mass j ≤ T * σ^(i+1)) (n l : ℕ)
    (hc : Charges odd (σ^i) w d a b e v) :
    Abstract.Pieces K σ ρ₀ i l odd w d a b e (result A g m n (l-(i+1)) j v) := by
  refine ⟨w*|d|,w*e,w*(σ^i*b),w*((σ^i)^2*|a|),w*b,w*(σ^i*|a|),
    le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,?_⟩
  apply (F.actual_joined I cuts h room hT ht hu.source hs hj hK n (l-(i+1)) v).mono
  · cases odd
    · exact hc.same
    · exact hc.cross
  · have hh := map_add_le_add Anchored.size (component odd v.val) (component (!odd) v.val)
    rw [PairPlan.component_pair] at hh
    exact hh.trans (add_le_add hc.same hc.cross)

end Charges
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
