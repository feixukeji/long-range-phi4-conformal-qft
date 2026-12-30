import ConformalPhi4.WardFillData
import ConformalPhi4.WardFillSum

/-! Local cost of a marked polymer and a compatible family avoiding it.
The source anchor left over after deleting Y need not be connected. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Fill
noncomputable section
open Flow Flow.FC Tiling Extraction Reblock Step Polymer Cluster Ins Classical
set_option maxHeartbeats 1100000
open BMS.Unit
variable {L σ : ℕ} {hσ : 2 ≤ σ} {B X Y Λ : Finset Blk} {h t κ β : ℝ}
  {K k : ∀ X, Activity σ hσ X} {v : ∀ l : Blk, Field σ hσ {l} → ℂ}
  (H : Good B h t v) (ho : Odd L)
  (hs : SupportedOnPolymers L 0 (fun X => K X))
  (hk : SupportedOnPolymers L 0 (fun X => k X))
  (hb : IsPoly L 0 B) {x : Blk} (hx : ∀ X, x ∉ X → ∀ φ, k X φ = 0)
variable {C : Finset (Finset Blk)}

def idx (L : ℕ) (B X Y : Finset Blk) :=
  (fat (Tch L) (X \ Y) (B \ Y)).filter fun C => (B \ Y) ∪ U C = X \ Y

def item (L : ℕ) (v : ∀ i : Blk, Field σ hσ {i} → ℂ)
    (K k : ∀ X, Activity σ hσ X) (B X Y : Finset Blk) (C : Finset (Finset Blk))
    (φ : Field σ hσ X) :=
  (if Apart (Tch L) Y B then 0 else readSub k Y φ) *
    ((∏ i ∈ (B \ Y) \ U C, cell v φ i) *
      ∏ W ∈ C, outside (Tch L) Y (fun T => readSub K T φ) W)

include hx in
lemma expansion (φ : Field σ hσ X) :
    join L v K k B X φ =
      ∑ Y ∈ X.powerset.filter (fun Y => x ∈ Y), ∑ C ∈ idx L B X Y, item L v K k B X Y C φ := by
  rw [join,joinAt,← sum_filter_of_ne (p := fun Y => x ∈ Y) (by
    intro Y hY h; by_contra hy; apply h
    simp only [readSub,dif_pos (mem_powerset.mp hY),hx Y hy,ite_self,zero_mul])]
  exact sum_congr rfl fun Y _ => mul_sum _ _ _

include H in
lemma item_regular (K k : ∀ X, Activity σ hσ X) (L : ℕ) (X Y C) :
    Regular (item L v K k B X Y C) := by
  have ha : Regular (fun φ : Field σ hσ X => if Apart (Tch L) Y B then 0 else readSub k Y φ) := by
    by_cases h : Apart (Tch L) Y B
    · simp only [if_pos h]; exact Regular.const _
    simp only [if_neg h]; exact readSub_regular _ _ _
  refine ha.mul ((Regular.prod _ (fun i hi => H.cell_regular
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1 X)).mul (Regular.prod C (fun W _ => ?_)))
  by_cases h : Apart (Tch L) Y W
  · simp only [outside,if_pos h]; exact readSub_regular _ _ _
  simp only [outside,if_neg h]; exact Regular.const _

include H hx in
theorem regular (K : ∀ X, Activity σ hσ X) (L : ℕ) (X) :
    Regular (join L v K k B X) := by
  rw [funext (expansion (B := B) (K := K) (v := v) (L := L) hx (X := X))]
  exact Regular.sum _ fun Y _ => Regular.sum _ fun C _ => item_regular H K k L X Y C

variable {r : ℝ} {q : Option ℝ} (hr : 0 ≤ r) (he : r = h ∨ r = t)
  (hq : ∀ a, q = some a → 0 ≤ a)

include H ho hr he hq in
theorem item_cost (K k : ∀ X, Activity σ hσ X) (hy : Y ⊆ X) (hc : C ∈ idx L B X Y) :
    localCost r q (item L v K k B X Y C) ≤
      (if Apart (Tch L) Y B then 0 else localCost r q (k Y)) *
        (2^(B \ Y).card * ∏ W ∈ C, localCost r q (K W)) := by
  by_cases ha : Apart (Tch L) Y B
  · have hz : item L v K k B X Y C = fun _ => 0 := by funext φ; simp [item,ha]
    rw [hz]; cases q <;> simp [localCost,zeroFieldNorm,fieldNorm]
  rw [if_neg ha]
  by_cases hd : ∀ W ∈ C, Apart (Tch L) Y W
  swap
  · push Not at hd
    obtain ⟨W,hw,hn⟩ := hd
    have hz : item L v K k B X Y C = fun _ => 0 := by
      funext φ
      rw [item,prod_eq_zero hw (by simp [outside,hn]),mul_zero,mul_zero]
    rw [hz]; cases q <;> simp [localCost,zeroFieldNorm,fieldNorm]
  obtain ⟨hs,hF⟩ := mem_fams.mp (mem_filter.mp (mem_filter.mp hc).1).1
  have hne (W) (hw : W ∈ C) : W ≠ Y := by
    intro e
    obtain ⟨i,hi⟩ := hF.1 W hw
    exact (Finset.mem_sdiff.mp (hs W hw hi)).2 (e ▸ hi)
  have hn : Y ∉ C := fun h => hne _ h rfl
  let J : ∀ W, Activity σ hσ W := Function.update K Y (k Y)
  have hj (W) (hw : W ∈ C) : J W = K W := Function.update_of_ne (hne _ hw) _ _
  have hJ : J Y = k Y := Function.update_self ..
  have hf : (↑(insert Y C) : Set (Finset Blk)).PairwiseDisjoint id := by
    intro V hV W hW h
    rcases mem_insert.mp hV with hv|hv <;> rcases mem_insert.mp hW with hw|hw
    · exact (h (hv.trans hw.symm)).elim
    · subst V; exact apart_disjoint (tch_refl ho.pos) (hd W hw)
    · subst W; exact (apart_disjoint (tch_refl ho.pos) (hd V hv)).symm
    · exact apart_disjoint (tch_refl ho.pos) (hF.2 V hv W hw h)
  have hu : U (insert Y C) ⊆ X := U_sub fun W hw => by
    rcases mem_insert.mp hw with rfl|hw
    · exact hy
    · exact (hs W hw).trans sdiff_subset
  have heq : item L v K k B X Y C = fun φ =>
      (∏ W ∈ insert Y C, readSub J W φ) * ∏ i ∈ (B \ Y) \ U C, cell v φ i := by
    funext φ
    have h₁ : (∏ W ∈ C, outside (Tch L) Y (fun T => readSub K T φ) W) =
        ∏ W ∈ C, readSub J W φ := prod_congr rfl fun W hw => by
      simp only [outside,if_pos (hd W hw),readSub,hj W hw]
    have h₂ : readSub J Y φ = readSub k Y φ := by simp only [readSub,hJ]
    rw [item,if_neg ha,h₁,prod_insert hn,h₂]
    ring
  have hg : Good (B \ Y) h t v := fun i hi => H i (Finset.mem_sdiff.mp hi).1
  rw [heq]
  refine (hg.disjoint_cost (K := J) hr he hq sdiff_subset _ hf hu).trans_eq ?_
  rw [prod_insert hn,hJ,prod_congr (rfl : C = C) (fun W hw => congrArg
    (fun u : Activity σ hσ W => localCost r q u) (hj W hw))]
  ac_rfl

end
end ConformalPhi4.BMS.Fill
