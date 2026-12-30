import ConformalPhi4.Point.NewPiece

/-! 一次推进中所有非平凡分割的总误差。 -/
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

variable {Q : Finset (Finset ι)} {K : ℝ}

lemma count_parts (hr : s.card ≤ r) :
    ((parts s).erase (singles s)).card ≤ 2^(2^r) := by
  have h : (parts s).erase (singles s) ⊆ s.powerset.powerset := by
    intro Q hQ
    exact mem_powerset.mpr fun e he => mem_powerset.mpr (piece_subset (mem_erase.mp hQ).2 he).2
  refine (card_le_card h).trans ?_
  rw [card_powerset,card_powerset]
  gcongr <;> norm_num

lemma weight_ok {k : ℕ} (h : k ≤ r) : (k:ℝ) * loss r ≤ 1 := by
  rw [loss,← div_eq_mul_inv,div_le_one (by positivity)]
  exact (Nat.cast_le.mpr h).trans (by simp)

variable (hp : Ready g m r n (l+1) t s p) (hn : Advance g m n s p q)
    (hq : Ready g m r (n+1) l 1 s q)

def partRead (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (p : ι → Stage A)
    (Q : Finset (Finset ι)) (b : Bool) :=
  readMany A g m (n+1) l Q (gathered A g m n p b)

include hp hn hq d in
theorem part_bound (hr : s.card ≤ r) (hK : 0 ≤ K) (ih : Estimate A g m r s.card K)
    (hQ : Q ∈ parts s) (hne : Q ≠ singles s) :
    ‖readPair (later s p) (partRead A g m n l p Q)‖ ≤
      2 * (K * (piecesCap U C ε r ^ r * (total s q * toll s q))) := by
  have hm := fewer hQ hne
  have h₁ := pieces_one A U C r
  rw [hn.change]
  refine ih.rebuild (n := n+1) (l := l) hK hm (weight_ok (hm.le.trans hr)) le_rfl
    (mul_nonneg (pow_nonneg (zero_le_one.trans h₁) _) (mul_nonneg hq.total_pos.le hq.toll_nn)) ?_
  intro b
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hm)
  let _ : Nonempty ι := ⟨i⟩
  let _ : Nonempty (Stage A) := ⟨q i⟩
  choose! k hk using fun e (he : e ∈ Q) => (piece_subset hQ he).1
  have hx (e) (he : e ∈ Q) := (piece_subset hQ he).2
  choose! z hz using fun e he => new_piece d hp hn hq (hx e he) (hk e he)
    ((card_le_card (hx e he)).trans hr) b
  have hc (e) (he : e ∈ Q) := hx e he (hk e he)
  obtain ⟨hR,hc'⟩ := hq.regroup (k := k) (e := Q) (z := z) le_rfl hc (fun e he f hf hef =>
    pieces_separate hQ he hf (hk e he) (hef.symm ▸ hk f hf)) (fun e he => (hz e he).older)
  refine ⟨z,fun _ => True,hR,hq.partition_cost (z := z) hQ hne hr h₁
    (fun _ he => hR.price_pos he) (fun _ he => (hz _ he).price),hc',?_⟩
  intro c hec
  unfold partRead
  refine readMany_on A g m (n+1) l fun e he => ?_
  rw [Stage.select,if_pos trivial]
  apply (hz e he).represents
  rcases hec with ⟨f,hf,hv⟩|rfl
  swap
  · exact Or.inl rfl
  right
  by_cases hl : 1 < e.card
  swap
  · exact .inl hl
  have hne : e ≠ f := by
    rintro rfl
    exact Bool.false_ne_true (((hz _ he).fixed hl).symm.trans hv)
  rw [((hz f hf).older).same hv] at hv
  exact .inr fun j hj => hq.fixed (hc _ hf) hv (hx _ he hj) (fun h =>
    hne (pieces_separate hQ he hf hj (h.symm ▸ hk f hf)))

def partitionPrice (U : PairPlan P) (C ε K : ℝ) (r : ℕ) :=
  ((2^(2^r) : ℕ):ℝ) * (2 * (K * piecesCap U C ε r ^ r))

include hp hn hq d in
theorem part_error (hr : s.card ≤ r) (hK : 0 ≤ K) (ih : Estimate A g m r s.card K) :
    ‖emitted A g m n (l+1) s p - due A g m (n+1) l s q (fun _ => True)‖ ≤
      partitionPrice U C ε K r * toll s q * total s p := by
  let E := (parts s).erase (singles s)
  have h (b) : readMany A g m n (l+1) s (fun i => ((p i).out b).seq) =
      readMany A g m (n+1) l s (fun i => ((q i).raw b).seq) +
      ∑ Q ∈ E, partRead A g m n l p Q b := by
    rw [readMany_step d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical
      (fun i _ => ((p i).out b).before.admitted)]
    exact congrArg (· + _) (readMany_on _ _ _ _ _ fun i hi => ((hn.next i hi).advance b).symm)
  simp only [emitted,h,due,Stage.select,if_true,← hn.change]
  rw [contrast_add,add_sub_cancel_left,contrast_sum]
  let M := 2 * (K * (piecesCap U C ε r ^ r * (total s q * toll s q)))
  have hM : 0 ≤ M := by
    have := zero_le_one.trans (pieces_one A U C r)
    have := hq.total_pos
    have := hq.toll_nn
    unfold M; positivity
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g := fun _ => M)
    (fun _ hm => part_bound d hp hn hq hr hK ih (mem_erase.mp hm).2 (mem_erase.mp hm).1)) ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_parts hr)) hM).trans_eq ?_
  unfold partitionPrice M
  rw [hn.total_eq]
  ring

end
end ConformalPhi4.Point
