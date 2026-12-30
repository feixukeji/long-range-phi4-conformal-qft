import ConformalPhi4.WardEarlyOutput

/-! Joined estimate from an arbitrary step in the initial box.
No lower bound on the remaining depth is needed. -/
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
variable {r l : ℕ} {w : Family A} {a : ℝ}
    (hj : Located (blocks r) j) (ht : mass j ≤ T)
    (hw : Volume.Input A (2*P.κ) (regionAt P.L (blocks r) i) w)
    (hr : RealData (values w)) (ha : 0 ≤ a)
    (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)

def earlyRead (A : D.Dynamics P ε) (g m : ℝ) (n i t : ℕ) (j : E3 → ℝ) (w : Data A) :=
  (terminal A g m (n+i+t) (earlyPath A g m n i j w t)).re

lemma earlyRead_add (n t : ℕ) (v : A.RealV)
    (hv : v.val.val = earlyPath A g m n i j (values w) l) :
    earlyRead A g m n i (l+t) j (values w) =
      result A g m (n+(i+l)) t (sourceAt P.L (scalingDimension ε) j (i+l)) v := by
  unfold result earlyRead earlyPath
  rw [hv,earlyPath,← source_add,← Nat.add_assoc n i l,propagate_add,Nat.add_assoc (n+i)]

include F I cuts h room hu hs hT hK hj ht hw hr ha hb in
theorem early_joined (n t : ℕ) (h₁ : 0 < l) (h₂ : r ≤ i+l) (h₃ : (P.L:ℝ)^(i+l) ≤ K) :
    let b := earlyPrice U T l * a
    Abstract.Joined K σ ρ₀ i t b b (earlyRead A g m n i t j (values w)) := by
  intro b
  have p := budget A ((price_one _ _ _).trans hK)
  obtain ⟨v,hv,hv'⟩ := F.early_center hu hj ht hw hr ha hb n h₁ h₂
  obtain ⟨c,u,hc,hu',hr',_,hz⟩ := F.source_tail I cuts h room hu hs hT hK n (i+l) v hj.1 ht
  let B' := fun a => Anchored.size (u a).val
  let E := fun a => Anchored.size (A.realEven (u a)).val
  have hb' : B' 0 ≤ b := by unfold B'; rw [hu']; exact hv'
  have hq := hr'.prefixAt p (prefix_room A h₃) hc hb'
  have h₀ : Abstract.prepend l 0 c 0 = 0 := Abstract.prepend_before _ _ h₁
  have he : |earlyRead A g m n i t j (values w) - Abstract.prepend l 0 c t| ≤
      Abstract.prepend l b E t := by
    by_cases ht' : t < l
    · rw [Abstract.prepend_before _ _ ht',Abstract.prepend_before _ _ ht',sub_zero]
      exact AtZero.bound F I _ (F.early_output hu hj ht hw hr ha hb n t ht'.le).2.2.2
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht')
    rw [Abstract.prepend_at,Abstract.prepend_at,earlyRead_add n a v hv]
    exact hz a
  have hh := hq.joined p h₀ he
  rw [Abstract.prepend_before _ _ h₁,Abstract.prepend_before _ _ h₁] at hh
  exact hh

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
