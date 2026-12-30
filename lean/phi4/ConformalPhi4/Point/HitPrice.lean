import ConformalPhi4.Point.Rebuild

/-! 扣投影时，同层收集到其余根的任一非空子集。
损失一份 1/(r+1) 权，同时补偿被扣根和收集根的标度。 -/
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

variable {e : Finset ι} {K : ℝ}

omit [DecidableEq ι] in
lemma level_down {k : ℕ} (hk : k < s.card) (ht : (s.card:ℝ) * loss r ≤ t) :
    (k:ℝ) * loss r ≤ t - loss r := by
  rw [le_sub_iff_add_le,← add_one_mul]
  have hk' : (k:ℝ)+1 ≤ s.card := by exact_mod_cast hk
  exact (mul_le_mul_of_nonneg_right hk' (loss_pos _).le).trans ht

omit [DecidableEq ι] in
lemma weight_nonneg (ht : (s.card:ℝ) * loss r ≤ t) : 0 ≤ t :=
  (mul_nonneg (Nat.cast_nonneg _) (loss_pos r).le).trans ht

lemma Ready.hit (h : Ready g m r n l t (insert i s) p) (hi : i ∉ s)
    (he : e ⊆ s) (hne : e.Nonempty) (hr : (insert i s).card ≤ r)
    (b c : Bool) :
    ∃ j ∈ e, (p i).cost * (rebate (loss r) (separation ((p i).site b) ((p j).site c)) *
      ∏ k ∈ e, (p k).cost) ≤ (p i).price * (p i).used * total e p := by
  obtain ⟨j,hj,hf⟩ := exists_max_image e (fun j => separation ((p i).site b) ((p j).site c)) hne
  have hh := insert_subset_insert i he
  have hni : i ∉ e := fun h => hi (he h)
  let f := fun k => (p k).price * (p k).used
  have h₀ : ∀ k ∈ insert i e, 0 ≤ f k := fun _ hk =>
    mul_nonneg (h.price_pos (hh hk)).le (h.used_pos (hh hk)).le
  have hb : rebate (loss r) (separation ((p i).site b) ((p j).site c)) *
      (∏ k ∈ insert i e, (p k).cost) ≤ ∏ k ∈ insert i e, f k := by
    refine rebate_prod le_rfl (sep_nn ..) ((card_le_card hh).trans hr)
      (fun k hk => (h.valid (hh hk)).pos.le) h₀ fun k hk => ?_
    rcases mem_insert.mp hk with rfl|hk
    · exact h.pay (mem_insert_self ..) (mem_insert_of_mem (he hj))
        (fun heq => hni (heq ▸ hj)) b c
    have hg := h.pay (mem_insert_of_mem (he hk)) (mem_insert_self ..)
      (fun heq => hni (heq.symm ▸ hk)) c b
    rw [sep_symm] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (stretch_mono _ (hf _ hk)) (h₀ _ (mem_insert_of_mem hk)))
  rw [prod_insert hni,prod_insert hni,mul_left_comm] at hb
  refine ⟨j,hj,hb.trans (mul_le_mul_of_nonneg_left (prod_le_prod
    (fun k hk => h₀ k (mem_insert_of_mem hk)) ?_) (h₀ _ (mem_insert_self ..)))⟩
  intro k hk
  exact mul_le_of_le_one_right (h.price_pos (mem_insert_of_mem (he hk))).le
    (h.used_le (mem_insert_of_mem (he hk)))

def contactCap (P : Plan N) (ε : ℝ) (r : ℕ) :=
  (1 + ∑ j ∈ range (r+1), Volume.unitCost P j) *
    (1 + Dynamics.Frame.wickPrice P ε .linear)

omit [NeZero P.L] in
lemma contactCap_pos (A : D.Dynamics P ε) (r : ℕ) : 0 < contactCap P ε r :=
  mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => (Volume.unitCost_pos ..).le))
    (add_pos zero_lt_one (Dynamics.Frame.wickPrice_pos A .linear))

omit [NeZero P.L] in
lemma contactCap_le (A : D.Dynamics P ε) (hn : n ≤ r) {a : ℝ}
    (ha : a = 1 ∨ a = Dynamics.Frame.wickPrice P ε .linear) :
    Volume.unitCost P n * a ≤ contactCap P ε r := by
  have hc : Volume.unitCost P n ≤ ∑ j ∈ range (r+1), Volume.unitCost P j :=
    single_le_sum (f := Volume.unitCost P) (fun j _ => (Volume.unitCost_pos P j).le) (mem_range.mpr (Nat.lt_succ_of_le hn))
  have hp := Dynamics.Frame.wickPrice_pos A .linear
  have hk := Volume.unitCost_pos P n
  refine mul_le_mul (hc.trans (le_add_of_nonneg_left zero_le_one)) ?_ ?_
    (zero_le_one.trans (le_add_of_nonneg_right (hk.le.trans hc))) <;>
    rcases ha with rfl|rfl <;> linarith

end
end ConformalPhi4.Point
