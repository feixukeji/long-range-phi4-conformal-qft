import ConformalPhi4.Point.TouchRead

/-! 余下标记可含尚未进入共同锚块的差分。被扣项固定时，对其
所有非空校正后再取差，进入已经严格降阶的读数估计。 -/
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
variable {e f : Finset ι} {K : ℝ} {u : ι → Prop} {b : Bool}
variable (h : Ready g m r n l t (insert i s) p) (hi : i ∉ s)
  (hr : (insert i s).card ≤ r) (ht : ((insert i s).card:ℝ) * loss r ≤ t)
  (ht' : t ≤ 1) (hK : 0 ≤ K) (ih : Estimate A g m r (insert i s).card K)

open Dynamics.Frame

def debitCap (P : Plan N) (C ε K : ℝ) (r : ℕ) :=
  K + (2:ℝ)^r * (2 * (K * (carryPrice P C ε * contactCap P ε r)))

def shareDue (x : Stage A) := x.price * x.used / x.cost

lemma shareDue_pos {x : Stage A} (h : Stage.Valid g m n t x) : 0 < shareDue x :=
  div_pos (mul_pos h.positive h.active) h.pos

omit [NeZero P.L] in
lemma debitCap_nn (A : D.Dynamics P ε) (hK : 0 ≤ K) (C : ℝ) (r : ℕ) :
    0 ≤ debitCap P C ε K r := by
  have := carry_pos A C
  have := contactCap_pos A r
  unfold debitCap; positivity

omit [NeZero P.L] [DecidableEq ι] in
lemma env_admit (A : D.Dynamics P ε) (p : ι → Stage A) (u : ι → Prop)
    (c : Bool) (j : ι) : Admitted A (environment p u c j) :=
  (envPackets p u c j).before.admitted

omit [NeZero P.L] in
lemma env_update (p : ι → Stage A) (u : ι → Prop) (c : Bool) (i : ι) (z : Packet A) :
    (fun j => (Function.update (envPackets p u c) i z j).seq) =
      Function.update (environment p u c) i z.seq := by
  funext j
  by_cases hj : j = i <;> simp [hj,environment]

include d h hi hr ht ht' hK ih in
theorem debit_sum (hB : IsPoly P.L 0 B) (h₈ : B.card ≤ 8) (hb : (p i).site b ∈ B)
    (hf : f ⊆ {i}) (v : Bool → ι → Packet A)
    (hw : ∀ c, ∀ j ∈ s, v c j = envPackets p u c j)
    (hx : ∀ c c', i ∈ f → v c i = v c' i)
    (hv : ∀ c, i ∈ f → (v c i).IsReal ∧ Weighted t (v c i) (wickPrice P ε .linear)) :
    ‖readPair (changed s p) (fun c => ∑ e ∈ groups s,
      absorbed A g m n l B i s (fun j => (v c j).seq) f e)‖ ≤
      (2:ℝ)^r * (2 * (K * (touchPrice C r (p i) * total s p))) := by
  rw [contrast_sum]
  have hs := h.restrict (subset_insert i s)
  have hp := touch_positive (h.valid (mem_insert_self ..)) C r
  have hv' := hs.total_pos
  have hcount : ((groups s).card:ℝ) ≤ (2:ℝ)^r := by
    have hl := (card_le_card (erase_subset (∅ : Finset ι) s.powerset)).trans
      ((card_powerset s).le.trans (Nat.pow_le_pow_right (by decide)
        ((card_le_card (subset_insert i s)).trans hr)))
    exact_mod_cast hl
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hcount (by positivity)))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun e hmem => ?_
  obtain ⟨hne,he⟩ := mem_groups.mp hmem
  refine touch_read d h hi hr ht ht' hK ih hB h₈ hb hf he hne v ?_ hw hx
  intro c
  exact ⟨fun k hk => hw c k (he hk),fun hh => hv c
    ((mem_union.mp hh).resolve_right (fun h => hi (he h)))⟩

include d h hi hr ht ht' hK ih in
theorem debit_test (u : ι → Prop) {w : Sequence}
    (hw : Debit A g m n ((p i).site b) (wickPrice P ε .linear) w
      ((p i).cost ≤ (p i).price * (p i).used)) :
    ‖readPair (changed s p) (fun c => Volume.pinned A g m n l i s (environment p u c) w)‖ ≤
      debitCap P C ε K r * shareDue (p i) * total s p := by
  have hs := h.restrict (subset_insert i s)
  have hv := h.valid (mem_insert_self ..)
  have h₀ := hs.total_pos
  have hp := shareDue_pos hv
  have heq : debitCap P C ε K r * shareDue (p i) * total s p =
      K * shareDue (p i) * total s p +
      (2:ℝ)^r * (2 * (K * (touchPrice C r (p i) * total s p))) := by
    unfold debitCap shareDue touchPrice
    ring
  rw [heq]
  have had (c) (j) (_ : j ∈ s) := env_admit A p u c j
  cases hw with
  | unit ok B hB h₈ hb he =>
    have hh (c) := readMany_unit d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical (had c) n l hi hB
    have hu (c) := eq_sub_of_add_eq (hh c).symm
    rw [he]
    simp only [hu]
    rw [contrast_sub]
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · have hn : s.card < (insert i s).card := by rw [card_insert_of_notMem hi]; omega
      have h₁ : 1 ≤ shareDue (p i) := (one_le_div hv.pos).mpr ok
      exact (ih hn ((level_down hn ht).trans (sub_le_self _ (loss_pos _).le)) ht' hs u).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK h₁) h₀.le)
    exact debit_sum d h hi hr ht ht' hK ih hB h₈ hb (empty_subset _) (envPackets p u)
      (fun _ _ _ => rfl) (by simp) (by simp)
  | field B hB h₈ hb z hloc hre hcost he =>
    have hb' : z.site ∈ B := hloc.symm ▸ hb
    have hh (c) := readMany_field d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical (had c)
      n l hi hB hb'
    have hm := debit_sum d h hi hr ht ht' hK ih hB h₈ hb (f := {i}) (u := u) subset_rfl
      (fun c => Function.update (envPackets p u c) i z)
      (fun c j hj => Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) ..)
      (by simp) (fun c _ => by rw [Function.update_self]
                               exact ⟨hre,ActivityBall.drop (Weighted.of_spare hcost) ht'⟩)
    simp only [env_update] at hm
    have neg (c : Prop) (f : Bool → ℂ) : readPair c (fun b => -f b) = -readPair c f := by
      unfold readPair; split <;> ring
    rw [he]
    simp only [hh,neg,norm_neg]
    exact hm.trans (le_add_of_nonneg_left (by positivity))

end
end ConformalPhi4.Point
