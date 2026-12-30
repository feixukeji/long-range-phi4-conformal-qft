import ConformalPhi4.Point.PartitionError
import ConformalPhi4.Point.DebitError

/-! §7 的求和。按剩余根数归纳。首次降阶之前的任意多个
平凡步骤只支付各根已安排的层费，不重复乘以任何固定常数。 -/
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

variable {K : ℝ}

lemma telescope {E : Type} [NormedAddCommGroup E] {s : Finset ι}
    (f : (ι → Prop) → E) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (cong : ∀ u v, (∀ j ∈ s, u j = v j) → f u = f v)
    (step : ∀ i ∈ s, ∀ u v, u i → ¬v i → (∀ j ∈ s.erase i, u j = v j) →
      ‖f u - f v‖ ≤ a i) (u : ι → Prop) :
    ‖f u - f (fun _ => False)‖ ≤ ∑ i ∈ s, a i := by
  have hb (e : Finset ι) (he : e ⊆ s) : ‖f (· ∈ e) - f (fun _ => False)‖ ≤ ∑ i ∈ e, a i := by
    induction e using Finset.induction_on with
    | empty =>
      rw [cong _ (fun _ => False) (fun _ _ => by simp)]
      simp
    | @insert i e hi ih =>
      rw [sum_insert hi]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f (· ∈ e)) _).trans
        (add_le_add (step i (he (mem_insert_self ..)) _ _ (mem_insert_self ..) hi ?_)
          (ih ((subset_insert ..).trans he)))
      intro j hj
      simp [(mem_erase.mp hj).1]
  rw [cong u (· ∈ s.filter u) (fun _ hj => by simp [hj])]
  exact (hb _ (filter_subset ..)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i hi _ => ha i hi))

variable (hK : 0 ≤ K) (ih : Estimate A g m r s.card K)
    (hr : s.card ≤ r) (h : Ready g m r n l t s p)
    (ht : (s.card:ℝ) * loss r ≤ t) (ht' : t ≤ 1)

include d hK ih hr h ht ht' in
theorem correction_error (u : ι → Prop) :
    ‖due A g m n l s p u - emitted A g m n l s p‖ ≤
      2 * debitCap P C ε K r * toll s p * total s p := by
  rw [← emit d h,toll,mul_sum,sum_mul]
  refine telescope (due A g m n l s p) _ (fun i hi => mul_nonneg (mul_nonneg
    (mul_nonneg zero_le_two (debitCap_nn A hK C r)) (h.used_pos hi).le) h.total_pos.le) ?_ ?_ u
  · intro u v he
    refine congrArg (readPair _) (funext fun b => readMany_on _ _ _ _ _ fun j hj => ?_)
    rw [he j hj]
  intro i hi u v hu hv he
  have hs := insert_erase hi
  have h₁ : Ready g m r n l t (insert i (s.erase i)) p := by rw [hs]; exact h
  have h₂ := one_change d h₁ (notMem_erase i s) (by rwa [hs]) (by rwa [hs]) ht' hK
    (by rwa [hs]) hu hv he
  rwa [hs] at h₂

def rankCost (U : PairPlan P) (C ε K : ℝ) (r : ℕ) :=
  partitionPrice U C ε K r + 2 * debitCap P C ε K r

omit [NeZero P.L] in
lemma partition_nn (A : D.Dynamics P ε) (U : PairPlan P) (C : ℝ) (hK : 0 ≤ K) (r : ℕ) :
    0 ≤ partitionPrice U C ε K r := by
  have := zero_le_one.trans (pieces_one A U C r)
  unfold partitionPrice
  positivity

omit [NeZero P.L] in
lemma rank_nn (A : D.Dynamics P ε) (U : PairPlan P) (C : ℝ) (hK : 0 ≤ K) (r : ℕ) :
    0 ≤ rankCost U C ε K r :=
  add_nonneg (partition_nn A U C hK r) (mul_nonneg zero_le_two (debitCap_nn A hK C r))

include d hK ih hr h in
theorem settled :
    ‖emitted A g m n l s p‖ ≤
      (2 + rankCost U C ε K r * (balance s p - toll s p)) * total s p := by
  have hc := rank_nn A U C hK r
  induction l generalizing n p t with
  | zero =>
    exact (emitted_end d h).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg hc (sub_nonneg.mpr h.toll_le))) h.total_pos.le)
  | succ l recu =>
    obtain ⟨q,ha,hq⟩ := next_ready h
    have h₁ := part_error d h ha hq hr hK ih
    have h₂ := correction_error d hK ih hr hq (weight_ok hr) le_rfl (fun _ => True)
    have h₃ := recu hq
    rw [ha.total_eq] at h₂ h₃
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁
      ((norm_le_norm_sub_add _ _).trans (add_le_add h₂ h₃))).trans ?_)
    have hv : balance s q ≤ balance s p - toll s p :=
      le_sub_iff_add_le.mpr ((add_comm ..).trans_le ha.expense)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hv hc)) h.total_pos.le)
    unfold rankCost
    exact le_of_eq (by ring)

include d hK ih hr h ht ht' in
theorem at_rank (u : ι → Prop) :
    ‖due A g m n l s p u‖ ≤ (2 + rankCost U C ε K r * r) * total s p := by
  have h₁ := correction_error d hK ih hr h ht ht' u
  have h₂ := settled d hK ih hr h
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have hv := h.balance_le.trans (Nat.cast_le.mpr hr)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hv (rank_nn A U C hK r))) h.total_pos.le)
  have hb : 2 * debitCap P C ε K r ≤ rankCost U C ε K r :=
    le_add_of_nonneg_left (partition_nn A U C hK r)
  exact (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb h.toll_nn)
    h.total_pos.le) le_rfl).trans_eq (by ring)

include d in
theorem rank_estimate (r k : ℕ) (hk : k ≤ r+1) : ∃ K ≥ 0, Estimate A g m r k K := by
  induction k with
  | zero => exact ⟨0,le_rfl,fun hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ k recu =>
    obtain ⟨K,hK,ih⟩ := recu (by omega)
    refine ⟨max K (2 + rankCost U C ε K r * r),hK.trans (le_max_left ..),?_⟩
    intro κ _ s p n l t hn ht ht' hs u
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hv|hv
    · exact (ih hv ht ht' hs u).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) hs.total_pos.le)
    subst k
    exact (at_rank d hK ih (by omega) hs ht ht' u).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hs.total_pos.le)

include d in
theorem read_bound (r : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {κ : Type} [DecidableEq κ] {s : Finset κ} {p : κ → Stage A} {n l},
      s.card ≤ r → Ready g m r n l 1 s p →
      ‖due A g m n l s p (fun _ => True)‖ ≤ K * total s p := by
  obtain ⟨K,hK,hh⟩ := rank_estimate d r (r+1) le_rfl
  exact ⟨K,hK,fun hn hs => hh (Nat.lt_succ_of_le hn) (weight_ok hn) le_rfl hs _⟩

end
end ConformalPhi4.Point
