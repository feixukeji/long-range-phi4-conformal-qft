import ConformalPhi4.Point.Rebuild

/-! 对一个分割，把各合并根的价格相乘。只需从一个非平凡分量
取出本层的可求和因子。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {n l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}
variable {p q : ι → Stage A} {ν : Limit.Law} (d : Limit.PointCase F U ν)

variable {Q : Finset (Finset ι)} {e : Finset ι} {K : ℝ}

lemma product_small {f : ι → ℝ} (hf : ∀ i ∈ e, 0 ≤ f i)
    (hu : ∀ i ∈ e, f i ≤ 1) (hi : i ∈ e) : ∏ i ∈ e, f i ≤ f i := by
  rw [← mul_prod_erase e f hi]
  exact mul_le_of_le_one_right (hf _ hi)
    (prod_le_one (fun j hj => hf j (mem_erase.mp hj).2) (fun j hj => hu j (mem_erase.mp hj).2))

lemma joined_piece (h : Q ∈ parts s) (hne : Q ≠ singles s) : ∃ t ∈ Q, 1 < t.card := by
  by_contra! hv
  have hh := sum_le_sum hv
  have hf := fewer h hne
  rw [← count h, sum_const,smul_eq_mul,mul_one] at hh
  exact hf.not_ge hh

lemma pieces_separate (h : Q ∈ parts s) {a b : Finset ι}
    (ha : a ∈ Q) (hb : b ∈ Q) (hi : i ∈ a) (hi' : i ∈ b) : a = b :=
  by_contra fun hn => disjoint_left.mp ((mem_filter.mp h).2 ha hb hn) hi hi'

omit [DecidableEq ι] in
lemma one_piece (he : ¬ 1 < e.card) (hi : i ∈ e) : e = {i} :=
  eq_singleton_iff_unique_mem.mpr ⟨hi,fun _ hj => card_le_one.mp (le_of_not_gt he) _ hj _ hi⟩

def portion (p : ι → Stage A) (e : Finset ι) :=
  if 1 < e.card then ∏ j ∈ e, (p j).used else 1

def piecesCap (U : PairPlan P) (C ε : ℝ) (r : ℕ) :=
  1 + ∑ j ∈ range (r+1), carryPrice P C ε * mergeCost U j

omit [NeZero P.L] in
lemma pieces_one (A : D.Dynamics P ε) (U : PairPlan P) (C : ℝ) (r : ℕ) :
    1 ≤ piecesCap U C ε r := le_add_of_nonneg_right (sum_nonneg fun _ _ =>
  mul_nonneg (carry_pos A C).le (mergeCost_pos ..).le)

omit [NeZero P.L] in
lemma pieces_le (A : D.Dynamics P ε) (U : PairPlan P) (C : ℝ) (hn : n ≤ r) :
    carryPrice P C ε * mergeCost U n ≤ piecesCap U C ε r :=
  le_trans (single_le_sum (s := range (r+1)) (f := fun j => carryPrice P C ε * mergeCost U j)
    (fun _ _ => mul_nonneg (carry_pos A C).le (mergeCost_pos ..).le)
    (mem_range.mpr (Nat.lt_succ_of_le hn))) (le_add_of_nonneg_left zero_le_one)

namespace Ready
variable (h : Ready g m r n l t s p)
include h

omit [DecidableEq ι] in
lemma portion_bounds (he : e ⊆ s) :
    0 ≤ portion p e ∧ portion p e ≤ 1 := by
  unfold portion
  split
  · exact ⟨prod_nonneg fun j hj => (h.used_pos (he hj)).le,
      prod_le_one (fun j hj => (h.used_pos (he hj)).le) (fun j hj => h.used_le (he hj))⟩
  exact ⟨zero_le_one,le_rfl⟩

lemma portion_one (he : e ⊆ s) (hl : 1 < e.card) : portion p e ≤ toll s p := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_trans Nat.zero_lt_one hl)
  rw [portion,if_pos hl]
  exact (product_small (fun j hj => (h.used_pos (he hj)).le)
    (fun j hj => h.used_le (he hj)) hi).trans
    (single_le_sum (s := s) (f := fun j => (p j).used) (fun _ hj => (h.used_pos hj).le) (he hi))

lemma partition_cost (hQ : Q ∈ parts s) (hne : Q ≠ singles s) (hr : s.card ≤ r)
    (hK : 1 ≤ K) {z : Finset ι → Stage A}
    (hp : ∀ e ∈ Q, 0 < (z e).price)
    (hz : ∀ e ∈ Q, (z e).price ≤ K * (total e p * portion p e)) :
    total Q z ≤ K^r * (total s p * toll s p) := by
  obtain ⟨e,he,hv⟩ := joined_piece hQ hne
  have hb (e) (he : e ∈ Q) := h.portion_bounds (piece_subset hQ he).2
  have ht := (product_small (fun _ ht => (hb _ ht).1) (fun _ ht => (hb _ ht).2) he).trans
    (h.portion_one (piece_subset hQ he).2 hv)
  refine (prod_le_prod (fun _ hi => (hp _ hi).le) hz).trans ?_
  rw [prod_mul_distrib,prod_const,prod_mul_distrib,show (∏ e ∈ Q, total e p) = total s p from
    product_of_parts hQ _]
  exact mul_le_mul (pow_le_pow_right₀ hK ((fewer hQ hne).le.trans hr))
    (mul_le_mul_of_nonneg_left ht h.total_pos.le)
    (mul_nonneg h.total_pos.le (prod_nonneg fun _ hu => (hb _ hu).1))
    (pow_nonneg (zero_le_one.trans hK) _)

omit [DecidableEq ι] in
lemma group_fee (he : e ⊆ s) (hi : i ∈ e) (hl : 1 < e.card) (hr : e.card ≤ r)
    (b : Bool) :
    ∃ j ∈ e, rebate 1 (separation ((p i).site b) ((p j).site b)) *
      ∏ j ∈ e, (p j).cost ≤ total e p * portion p e := by
  obtain ⟨j,hj,hf⟩ := farthest (z := fun i => (p i).site b) hi hl
  refine ⟨j,hj,?_⟩
  rw [portion,if_pos hl,total,← prod_mul_distrib]
  refine rebate_prod (loss_le _) (sep_nn ..) hr (fun _ hk => (h.valid (he hk)).pos.le)
    (fun _ hk => mul_nonneg (h.price_pos (he hk)).le (h.used_pos (he hk)).le) ?_
  intro k hk
  obtain ⟨l,hl,hkl,hg⟩ := hf k hk
  exact (h.pay (he hk) (he hl) hkl.symm b b).trans (mul_le_mul_of_nonneg_left
    (stretch_mono _ hg) (mul_nonneg (h.price_pos (he hk)).le (h.used_pos (he hk)).le))

end Ready
end
end ConformalPhi4.Point
