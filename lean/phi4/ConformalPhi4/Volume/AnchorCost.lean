import ConformalPhi4.Volume.StepJets

/-! Anchor-dependent weights are charged once in a compatible family,
even if the two anchors have the same coarse image. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Tiling BMS Cluster Polymer Extraction Reblock ActBound Classical

local instance (priority := high) anchorEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {t r : ℝ} {x y : Site a} {X : Finset (Site a)}

def atCost (x : Site a) (t : ℝ) (Y : Finset (Site a)) := if x ∈ Y then t else 1
def twoCost (x y : Site a) (t : ℝ) (Y : Finset (Site a)) := atCost x t Y * atCost y t Y

omit [NeZero a] in
lemma atCost_one (ht : 1 ≤ t) (x : Site a) (Y : Finset (Site a)) : 1 ≤ atCost x t Y := by
  unfold atCost; split <;> first | assumption | exact le_rfl

omit [NeZero a] in
lemma twoCost_one (ht : 1 ≤ t) (x y : Site a) (Y : Finset (Site a)) : 1 ≤ twoCost x y t Y :=
  one_le_mul_of_one_le_of_one_le (atCost_one ht _ _) (atCost_one ht _ _)

omit [NeZero a] in
lemma twoCost_le (ht : 1 ≤ t) (x y : Site a) (Y : Finset (Site a)) : twoCost x y t Y ≤ t*t := by
  refine mul_le_mul ?_ ?_ (zero_le_one.trans (atCost_one ht _ _)) (zero_le_one.trans ht)
  all_goals unfold atCost; split <;> first | exact le_rfl | exact ht

omit [NeZero a] in
lemma atCost_prod (x : Site a) (t : ℝ) {S : Finset (Finset (Site a))} (hs : PW (Apart Adj) id S) :
    ∏ Y ∈ S, atCost x t Y = atCost x t (U S) := by
  by_cases hx : x ∈ U S
  · obtain ⟨X,hX,hx'⟩ := mem_U.mp hx
    rw [prod_eq_single_of_mem X hX,atCost,atCost,if_pos hx,if_pos hx']
    exact fun Y hy hn => if_neg (fun hm => hs _ hy _ hX hn x hm x hx' (adj_refl _))
  rw [show atCost x t (U S) = 1 from if_neg hx]
  exact prod_eq_one fun Y hy => if_neg (fun hm => hx (mem_U.mpr ⟨Y,hy,hm⟩))

omit [NeZero a] in
lemma twoCost_prod (x y : Site a) (t : ℝ) {S : Finset (Finset (Site a))} (hs : PW (Apart Adj) id S) :
    ∏ Y ∈ S, twoCost x y t Y = twoCost x y t (U S) := by
  unfold twoCost; rw [prod_mul_distrib,atCost_prod x t hs,atCost_prod y t hs]

omit [NeZero a] in
lemma twoCost_map {b : ℕ} (q : Site a → Site b) {Z : Finset (Site b)}
    (hq : ∀ i ∈ X, q i ∈ Z) (ht : 1 ≤ t) (x y : Site a) :
    twoCost x y t X ≤ twoCost (q x) (q y) t Z := by
  have hf (i) : atCost i t X ≤ atCost (q i) t Z := by
    by_cases hi : i ∈ X
    · rw [atCost,atCost,if_pos hi,if_pos (hq i hi)]
    rw [atCost,if_neg hi]
    exact atCost_one ht _ _
  exact mul_le_mul (hf _) (hf _) (zero_le_one.trans (atCost_one ht _ _))
    (zero_le_one.trans (atCost_one ht _ _))

theorem exCost_anchor (ht : 1 ≤ t) (hr : 0 ≤ r) (x y : Site a)
    {k : Pol a ℝ} (hn : ∀ Y, 0 ≤ k Y) (X : Finset (Site a)) :
    exCost r (fun Y => twoCost x y t Y * k Y) X ≤ twoCost x y t X * exCost r k X := by
  let v := twoCost x y t
  let h := fun Y => v Y * k Y
  have hj (Y) : 0 ≤ jpCost a r Y := nact_nonneg (fun _ => hr) _
  have hv (Y) : 1 ≤ v Y := twoCost_one ht _ _ _
  have hb (Y) : (h + jpCost a r) Y ≤ v Y * (k + jpCost a r) Y := by
    rw [Pi.add_apply,Pi.add_apply,mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (hj _) (hv Y))
  unfold exCost
  rw [mul_left_comm (twoCost x y t X)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold nact Extraction.act
  rw [mul_sum]
  refine sum_le_sum fun C hc => ?_
  split
  swap
  · rw [mul_zero]
  rename_i ho
  rw [Step.prod_sum_elim,Step.prod_sum_elim,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => hr)
  have hu : ∀ i ∈ U C.toLeft, id i ∈ X := by
    intro i hi
    obtain ⟨Y,hY,hy⟩ := mem_U.mp hi
    rw [← (mem_filter.mp hc).2]
    exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hY,hy⟩
  have he := prod_le_prod (s := C.toLeft)
    (fun Y _ => add_nonneg (mul_nonneg (zero_le_one.trans (hv Y)) (hn Y)) (hj Y))
    (fun Y _ => hb Y)
  rw [prod_mul_distrib] at he
  have hp : (∏ Y ∈ C.toLeft, v Y) = v (U C.toLeft) := twoCost_prod x y t ho.1
  rw [hp] at he
  exact he.trans (mul_le_mul_of_nonneg_right (twoCost_map id hu ht x y)
    (prod_nonneg fun Y _ => add_nonneg (hn _) (hj _)))

end
end ConformalPhi4.Volume
