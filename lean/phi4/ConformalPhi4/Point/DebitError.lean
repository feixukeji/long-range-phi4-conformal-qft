import ConformalPhi4.Point.DebitSum
import ConformalPhi4.Point.Emit

/-! 同层逐根扣单位或收集差。其它根中至多一个变化，因而固定
被扣根的代表时，差分直接通过所有校正系数。 -/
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

def adjustmentRead (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (p : ι → Stage A)
    (i : ι) (s : Finset ι) (u : ι → Prop) (b c : Bool) :=
  Volume.pinned A g m n l i s (environment p u c) ((p i).raw b).seq -
    Volume.pinned A g m n l i s (environment p u c) ((p i).clean b).seq

include d h hi hr ht ht' hK ih in
theorem adjustment_estimate (u : ι → Prop) (b : Bool) :
    ‖readPair (changed s p) (adjustmentRead A g m n l p i s u b)‖ ≤
      debitCap P C ε K r * (p i).used * total (insert i s) p := by
  let R := debitCap P C ε K r * shareDue (p i) * total s p
  have hv := h.valid (mem_insert_self ..)
  have h₀ := (h.restrict (subset_insert i s)).total_pos
  have h₁ := debitCap_nn A hK C r
  have h₂ := shareDue_pos hv
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨E,x,f,hx,hf,he⟩ := hv.deduct b
  have hh (c) : adjustmentRead A g m n l p i s u b c =
      ∑ j ∈ E, (x j:ℂ) * Volume.pinned A g m n l i s (environment p u c) (f j) := by
    rw [adjustmentRead,pinned_split d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical
      (fun j _ => env_admit A p u c j) n l hi (fun j => (x j:ℂ)) f
      ((p i).raw b).before.admitted ((p i).clean b).before.admitted
      (fun j hj => (hf j hj).admitted d.ready.1 F.critical) he,add_sub_cancel_left]
  rw [funext hh,contrast_sum]
  have heq : debitCap P C ε K r * (p i).used * total (insert i s) p = (p i).cost * R := by
    have := hv.pos
    rw [total,prod_insert hi]
    unfold R shareDue total
    field_simp
  rw [heq]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx hR))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [contrast_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (debit_test d h hi hr ht ht' hK ih u (hf j hj)) (abs_nonneg _)

include d h hi hr ht ht' hK ih in
theorem adjustment_total (u : ι → Prop) :
    ‖readPair (changed (insert i s) p)
      (fun b => adjustmentRead A g m n l p i s u b b)‖ ≤
      2 * (debitCap P C ε K r * (p i).used * total (insert i s) p) := by
  refine contrast_bound (mul_nonneg (mul_nonneg (debitCap_nn A hK C r)
    (h.used_pos (mem_insert_self ..)).le) h.total_pos.le) fun b => ?_
  have h₀ := adjustment_estimate d h hi hr ht ht' hK ih u b
  by_cases hc : changed s p
  · left
    have hc' : changed (insert i s) p := by
      obtain ⟨j,hj,hd⟩ := hc
      exact ⟨j,mem_insert_of_mem hj,hd⟩
    have hs : (p i).diff = false := by
      obtain ⟨j,hj,hd⟩ := hc
      exact h.fixed (mem_insert_of_mem hj) hd (mem_insert_self ..) (fun h => hi (h.symm ▸ hj))
    obtain ⟨hr',hl'⟩ := (h.valid (mem_insert_self ..)).fixed hs
    cases b <;> simpa only [readPair,if_pos hc,if_pos hc',adjustmentRead,hr',hl'] using h₀
  right
  rw [readPair,if_neg hc] at h₀
  have ht (j) (hj : j ∈ s) : environment p u b j = environment p u true j := by
    have hd : (p j).diff = false := Bool.eq_false_iff.mpr (fun he => hc ⟨j,hj,he⟩)
    have he := (h.valid (mem_insert_of_mem hj)).select_eq hd (u j)
    cases b <;> simp [environment,envPackets,he]
  rw [adjustmentRead,pinned_on _ _ _ _ _ ht,pinned_on _ _ _ _ _ ht]
  exact h₀

include d h hi hr ht ht' hK ih in
theorem one_change {u v : ι → Prop} (hu : u i) (hv : ¬ v i)
    (huv : ∀ j ∈ s, u j = v j) :
    ‖due A g m n l (insert i s) p u - due A g m n l (insert i s) p v‖ ≤
      2 * debitCap P C ε K r * (p i).used * total (insert i s) p := by
  have he (b) : readMany A g m n l (insert i s) (environment p u b) -
      readMany A g m n l (insert i s) (environment p v b) =
      adjustmentRead A g m n l p i s u b b := by
    have h₁ : ∀ j ∈ insert i s, j ≠ i → environment p v b j = environment p u b j := by
      intro j hj hn
      simp only [environment,envPackets,huv _ ((mem_insert.mp hj).resolve_left hn)]
    rw [read_at _ _ _ _ _ (mem_insert_self ..) (u := environment p u b)
      (v := environment p u b) (fun _ _ _ => rfl),read_at _ _ _ _ _ (mem_insert_self ..) h₁,
      erase_insert hi,adjustmentRead]
    simp only [environment,envPackets,Stage.select,if_pos hu,if_neg hv]
  rw [due,due,← contrast_sub]
  change ‖readPair _ (fun b => readMany A g m n l (insert i s) (environment p u b) -
    readMany A g m n l (insert i s) (environment p v b))‖ ≤ _
  simp_rw [he]
  exact (adjustment_total d h hi hr ht ht' hK ih u).trans_eq (by ring)

end
end ConformalPhi4.Point
