import ConformalPhi4.Point.HitPrice

/-! 单位校正形成的根可以立刻启动较低阶的归纳假设。
初值只剩分数指数权，跨越下一层时恢复。 -/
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

open Dynamics.Frame
variable {e f : Finset ι} {K : ℝ} {u : ι → Prop} {b c : Bool}
local notation "W" => wickPrice P ε Wick.Power.linear

def touchPrice (C : ℝ) (r : ℕ) (x : Stage A) :=
  (carryPrice P C ε * contactCap P ε r) * (x.price * x.used) / x.cost

def envPackets (p : ι → Stage A) (u : ι → Prop) (c : Bool) :=
  fun j => (p j).select (u j) c

def Compatible (t : ℝ) (i : ι) (e f : Finset ι) (p : ι → Stage A) (u : ι → Prop)
    (c : Bool) (v : ι → Packet A) :=
  (∀ k ∈ e, v k = envPackets p u c k) ∧
    (i ∈ f → (v i).IsReal ∧ Weighted t (v i) (wickPrice P ε .linear))

lemma touch_positive {p : Stage A} (h : Stage.Valid g m n t p) (C : ℝ) (r : ℕ) :
    0 < touchPrice C r p :=
  div_pos (mul_pos (mul_pos (carry_pos A C) (contactCap_pos A r))
    (mul_pos h.positive h.active)) h.pos

omit [NeZero P.L] in
lemma touch_product {a : ι → ℝ} (hi : i ∉ e) (hf : e ⊆ f) (hf' : f ⊆ insert i e)
    (h : ∀ k ∈ e, a k = (p k).cost) (hi' : a i = W) :
    ∃ x, (x = 1 ∨ x = W) ∧ ∏ j ∈ f, a j = x * ∏ j ∈ e, (p j).cost := by
  by_cases ht : i ∈ f
  · have heq := Subset.antisymm hf' (insert_subset ht hf)
    exact ⟨W,.inr rfl,by rw [heq,prod_insert hi,hi',prod_congr rfl h]⟩
  have heq := Subset.antisymm
    (show f ⊆ e from fun j hj => (mem_insert.mp (hf' hj)).resolve_left (fun h => ht (h ▸ hj))) hf
  exact ⟨1,.inl rfl,by rw [heq,one_mul,prod_congr rfl h]⟩

variable (h : Ready g m r n l t (insert i s) p) (hi : i ∉ s)
  (hr : (insert i s).card ≤ r) (ht : ((insert i s).card:ℝ) * loss r ≤ t)
  (ht' : t ≤ 1) (he : e ⊆ s) (hne : e.Nonempty) (hf : e ⊆ f) (hf' : f ⊆ insert i e)

include d h hi hr ht ht' he hne hf hf' in
theorem touch_packet (hB : IsPoly P.L 0 B) (h₈ : B.card ≤ 8) (hb : (p i).site b ∈ B)
    {v : ι → Packet A} (hv : Compatible t i e f p u c v) :
    ∃ z : Stage A, From g m r n l (t-loss r) (p i) z ∧ z.diff = false ∧
      (∀ j, (z.raw j).seq = seqContacts A g m n B (fun k => (v k).seq) f) ∧
      z.price ≤ touchPrice C r (p i) * total e p := by
  let a := Function.update (fun k => (p k).cost) i W
  have hle := (card_le_card (hf'.trans (insert_subset_insert i he))).trans hr
  have hni : i ∉ e := fun h => hi (he h)
  have h₁ (k) (hk : k ∈ e) : a k = (p k).cost :=
    Function.update_of_ne (show k ≠ i from fun h => hni (h ▸ hk)) ..
  have h₂ : a i = W := Function.update_self ..
  have hs (k) (hk : k ∈ e) := h.valid (mem_insert_of_mem (he hk))
  have ha (k) (hk : k ∈ f) : 0 < a k ∧ (v k).IsReal ∧ Weighted t (v k) (a k) := by
    rcases mem_insert.mp (hf' hk) with rfl|hk'
    · rw [h₂]; exact ⟨wickPrice_pos A .linear,hv.2 hk⟩
    rw [hv.1 k hk',h₁ k hk']
    exact ⟨(hs _ hk').pos,(hs _ hk').select_real _ _,(hs _ hk').select_bound _ _⟩
  have hpos := (h.valid (mem_insert_self ..)).pos
  have ht₀ := weight_nonneg (level_down (show s.card < (insert i s).card by
    rw [card_insert_of_notMem hi]; omega) ht)
  obtain ⟨j,hj,hfee⟩ := h.hit hi he hne hr b c
  let δ := separation ((p i).site b) ((p j).site c)
  have hloc : (v j).site = (p j).site c := by
    rw [hv.1 _ hj]; exact (hs j hj).select_site _ _
  obtain ⟨w,hw,hseq,hre,hcost⟩ := contacts_packet (a := a) (s := f) d.ctx d.ready.1.toRoom n
    hB h₈ hb ht₀ (loss_pos r).le (by rwa [sub_add_cancel]) v
    (fun k hk => by rw [sub_add_cancel]; exact (ha k hk).2.2)
    (fun k hk => (ha k hk).1) (fun k hk => (ha k hk).2.1)
    (.inr ⟨j,hf hj,hloc⟩) (sep_gap _ _)
  have hpay : 0 < rebate (loss r) δ * (Volume.unitCost P f.card * ∏ k ∈ f, a k) :=
    mul_pos (rebate_pos ..) (mul_pos (Volume.unitCost_pos ..) (prod_pos fun k hk => (ha k hk).1))
  obtain ⟨z,hz,hz',hrw,hpr⟩ := carry d.ctx d.ready.1 d.ready.2.2.1 d.region n l r ht₀ hre hcost hpay
  refine ⟨z,.inr ⟨hz',hz,fun j => ⟨b,by rw [Stage.site,hrw,hw]⟩⟩,hz',
    fun k => by rw [hrw,hseq],?_⟩
  obtain ⟨x,hx,heq⟩ := touch_product hni hf hf' h₁ h₂
  rw [hpr,heq,touchPrice,div_mul_eq_mul_div,le_div_iff₀ hpos]
  have hn := h.restrict (he.trans (subset_insert ..))
  have hp := h.valid (mem_insert_self ..)
  have hv₁ := mul_le_mul_of_nonneg_left (contactCap_le A hle hx) (carry_pos A C).le
  have hnn := mul_nonneg (mul_nonneg hp.positive.le hp.active.le) hn.total_pos.le
  have hv₂ := mul_le_mul_of_nonneg_right hv₁ hnn
  have hx' : 0 < x := by rcases hx with rfl|rfl; exact zero_lt_one; exact wickPrice_pos A _
  have h₃ := mul_le_mul_of_nonneg_left hfee (mul_pos (carry_pos A C)
    (mul_pos (Volume.unitCost_pos P f.card) hx')).le
  unfold rebate at h₃
  exact le_trans (le_of_eq (by ring)) (h₃.trans (hv₂.trans_eq (by ring)))

end
end ConformalPhi4.Point
