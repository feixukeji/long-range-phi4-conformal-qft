import ConformalPhi4.Point.TouchPacket

/-! 同层非空校正项的实际多标记读数。 -/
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

lemma seqContacts_on (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk)
    {u v : ι → Sequence} (h : ∀ j ∈ s, u j = v j) :
    seqContacts A g m n B u s = seqContacts A g m n B v s := by
  funext a _
  unfold seqContacts siteContacts Point.Labels.mixed
  refine coeff_congr fun f hf => ?_
  rw [corners,corners]
  congr 2
  exact sum_congr rfl fun j hj => by rw [h j (hf hj)]

def environment (p : ι → Stage A) (u : ι → Prop) (b : Bool) :=
  fun j => (envPackets p u b j).seq

variable {e f : Finset ι} {K : ℝ} {u : ι → Prop} {b : Bool}
variable (h : Ready g m r n l t (insert i s) p) (hi : i ∉ s)
  (hr : (insert i s).card ≤ r) (ht : ((insert i s).card:ℝ) * loss r ≤ t)
  (ht' : t ≤ 1) (hK : 0 ≤ K) (ih : Estimate A g m r (insert i s).card K)

omit [NeZero P.L] in
lemma total_split (h : e ⊆ s) (p : ι → Stage A) :
    total e p * total (s \ e) p = total s p := by
  rw [mul_comm]; exact prod_sdiff h

include d h hi hr ht ht' hK ih in
theorem touch_read (hB : IsPoly P.L 0 B) (h₈ : B.card ≤ 8) (hb : (p i).site b ∈ B)
    (hf : f ⊆ {i}) (he : e ⊆ s) (hne : e.Nonempty)
    (v : Bool → ι → Packet A) (hv : ∀ c, Compatible t i e (f ∪ e) p u c (v c))
    (hw : ∀ c, ∀ j ∈ s, v c j = envPackets p u c j)
    (hx : ∀ c c', i ∈ f → v c i = v c' i) :
    ‖readPair (changed s p) (fun c => absorbed A g m n l B i s (fun j => (v c j).seq) f e)‖ ≤
      2 * (K * (touchPrice C r (p i) * total s p)) := by
  have hn : i ∉ s \ e := fun h => hi (mem_sdiff.mp h).1
  have hs : (insert i (s \ e)).card < (insert i s).card := by
    rw [card_insert_of_notMem hi,card_insert_of_notMem hn,card_sdiff_of_subset he]
    have h₁ := card_pos.mpr hne
    have h₂ := card_le_card he
    omega
  have hle : f ∪ e ⊆ insert i e := union_subset
    (hf.trans (singleton_subset_iff.mpr (mem_insert_self ..))) (subset_insert ..)
  have hh := h.restrict (subset_insert i s)
  have h₀ := level_down hs ht
  have ht₁ := sub_le_self t (loss_pos r).le
  have hsi := insert_subset_insert i (sdiff_subset (s := s) (t := e))
  refine ih.rebuild (n := n) (l := l) hK hs h₀ (ht₁.trans ht')
    (mul_pos (touch_positive (h.valid (mem_insert_self ..)) C r) hh.total_pos).le ?_
  intro c
  obtain ⟨z,hz,hz',hraw,hpr⟩ := touch_packet d h hi hr ht ht' he hne
    subset_union_right hle hB h₈ hb (hv c)
  let q := Function.update p i z
  have heq (j) (hj : j ∈ s) : q j = p j :=
    Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) ..
  have heq' : q i = z := Function.update_self ..
  have hfrom (j) (hj : j ∈ insert i (s \ e)) : From g m r n l (t-loss r) (p j) (q j) := by
    rcases mem_insert.mp hj with rfl|hj'
    · rwa [heq']
    exact .inl (heq _ (mem_sdiff.mp hj').1)
  obtain ⟨hq,_⟩ := h.regroup (e := insert i (s \ e)) (k := id) ht₁
    (fun _ h => hsi h) Function.injective_id.injOn hfrom
  have hd (hc : changed (insert i (s \ e)) q) : ∃ j ∈ s \ e, (p j).diff = true := by
    obtain ⟨j,hj,hj'⟩ := hc
    rcases mem_insert.mp hj with rfl|hj
    · rw [heq',hz'] at hj'
      contradiction
    rw [heq j (mem_sdiff.mp hj).1] at hj'
    exact ⟨j,hj,hj'⟩
  refine ⟨q,fun k => k = i ∨ u k,hq,?_,?_,?_⟩
  · rw [total,prod_insert hn,heq',prod_congr rfl
      (show ∀ j ∈ s \ e, (q j).price = (p j).price from
        fun j hj => congrArg Stage.price (heq j (mem_sdiff.mp hj).1))]
    have ht₂ := (hh.restrict (sdiff_subset (t := e))).total_pos
    exact (mul_le_mul_of_nonneg_right hpr ht₂.le).trans_eq (by rw [mul_assoc,total_split he])
  · intro hc
    obtain ⟨j,hj,hv⟩ := hd hc
    exact ⟨j,(mem_sdiff.mp hj).1,hv⟩
  intro c' hc
  have hsame (k) (hk : k ∈ f ∪ e) : (v c k).seq = (v c' k).seq := by
    rcases mem_union.mp hk with hk|hk
    · have := mem_singleton.mp (hf hk)
      subst k; rw [hx c c' hk]
    rcases hc with hc|rfl
    swap
    · rfl
    obtain ⟨j,hj,hj'⟩ := hd hc
    have he' := mem_sdiff.mp hj
    have hdk := hh.fixed he'.1 hj' (he hk) (fun h => he'.2 (h ▸ hk))
    have hvk := (hh.valid (he hk)).select_eq hdk (u k)
    rw [hw c k (he hk),hw c' k (he hk),envPackets,envPackets]
    cases c <;> cases c' <;> simp [hvk]
  unfold absorbed Volume.pinned
  refine readMany_on A g m n l fun k hk => ?_
  rcases mem_insert.mp hk with rfl|hk
  · rw [Function.update_self,heq',Stage.select,if_pos (Or.inl rfl),hraw]
    exact seqContacts_on _ _ _ _ _ hsame
  have hm := (mem_sdiff.mp hk).1
  have hki : k ≠ i := fun h => hi (h ▸ hm)
  rw [Function.update_of_ne hki,heq k hm,hw c' k hm]
  simp [envPackets,hki]

end
end ConformalPhi4.Point
