import ConformalQFT.SpinUniquenessExpect

/-! The total source-edge weight is of order `h` per site. The weight of
the edges incident to a block is bounded by a constant times its size. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology Griffiths SpinCompact
open private Griffiths.row_bound from ConformalQFT.SpinBoundFourth
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {s g m h C : ℝ} {E : Finset Site}

lemma diag_budget (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (h1 : ExpBound (finiteLaw s g m h E) 1 C) (h0 : ExpBound (finiteLaw s g m 0 E) 1 C)
    (B : Set E) (b : Bit) {k : ℕ} (hk : k+1 ≤ 4) :
    normInt s g m h (fun u => sumObs (diagonal B) (rates s h) 0 b u ^ (k+1)) ≤
      2000000*C * (Fintype.card B : ℝ)^(k+1) := by
  let N := (Fintype.card B : ℝ)
  have ht (i : B) := budget_bound hs hg h1 h0 i.val
  have hu := norm_sum (f := fun i : B => budget i.val) (fun i => (ht i).1)
  refine (norm_mono hs hg (WInt.sumObs_pow _ (by positivity) _ _ _ _ _) (hu.1.mul (N^k))
    (fun u => ?_)).trans ?_
  · rw [diagonal_obs]
    let F (i : B) := factor (i.val,some i.val) 0 b u
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs F _) _).trans ?_
    have hp := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun i => |F i|)
      (fun i _ => abs_nonneg _) k
    rw [Finset.card_univ] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun i _ => self_bound _ _ _ hk) (by positivity))
  rw [norm_mul,hu.2]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ => (ht i).2)
    (by unfold N; positivity : 0 ≤ N^k)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_succ]
  unfold N
  ring

lemma external_budget (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (h1 : ExpBound (finiteLaw s g m h E) 1 C) (h0 : ExpBound (finiteLaw s g m 0 E) 1 C) :
    momentW (shiftA s g m) (g/4) (rates s h) (external (V := E)) 1 / normalization s g m h E ≤
      (E.card:ℝ) * (h * (2000000*C)) := by
  have ht := budget_bound hs hg h1 h0
  have hu := norm_sum (f := budget (E := E)) (fun i => (ht i).1)
  have he (u : Field E) : sumObs external (rates s h) 0 0 u = ∑ i : E, h * spin u i 0 := by
    rw [sumObs,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_option]
    simp [ind,external,rates_none,source]
    field_simp
  change normInt s g m h (fun u : Field E => sumObs external (rates s h) 0 0 u ^ 1) ≤ _
  refine (norm_mono hs hg (WInt.sumObs_pow _ (by positivity) _ _ _ _ _) (hu.1.mul h)
    (fun u => ?_)).trans ?_
  · rw [pow_one,he,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (external_bound i u) hh
  rw [norm_mul,hu.2,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hh
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (ht i).2

lemma row_rates (hs : s ∈ Ioo (0:ℝ) 1) (h : ℝ) (i : E) :
    ∑ j : E, rates s h (i,some j) ≤ |kinetic s 0| + 1 := by
  simp only [rates_some,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    J,← Finset.sum_div]
  linarith [Griffiths.row_bound hs i, le_abs_self (kinetic s 0),abs_nonneg (kinetic s 0)]

lemma touch_sum (hs : s ∈ Ioo (0:ℝ) 1) (hh : 0 ≤ h) (B : Set E) :
    (∑ i : E, ∑ j : E, ind (touches B (i,some j)) * rates s h (i,some j)) ≤
      2 * (Fintype.card B:ℝ) * (|kinetic s 0| + 1) := by
  let R (i j : E) := ind (i ∈ B) * rates s h (i,some j)
  have hsym (i j : E) : rates s h (j,some i) = rates s h (i,some j) := by
    rw [rates_some,rates_some,J,J, ← coupling_even s (j.val-i.val),neg_sub]
    simp only [eq_comm (a := i)]
  have he (i j : E) : ind (touches B (i,some j)) * rates s h (i,some j) ≤ R i j + R j i := by
    unfold R
    rw [hsym,← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (rates_nn hs hh _)
    by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [ind,touches,hi,hj]
  have hr : (∑ i : E, ∑ j : E, R i j) ≤ (Fintype.card B : ℝ) * (|kinetic s 0| + 1) := by
    unfold R
    simp only [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row_rates hs h i)
      (ind_nn (i ∈ B))).trans_eq ?_
    rw [← Finset.sum_mul]
    congr 1
    simp [ind,Fintype.card_subtype]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => he i j).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => R j i)]
  linarith

def incidentCost (s C : ℝ) := 2000000*C + 4000000*C * (2*(|kinetic s 0|+1))

lemma touch_budget (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : h ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ C) (h1 : ExpBound (finiteLaw s g m h E) 1 C)
    (h0 : ExpBound (finiteLaw s g m 0 E) 1 C) (B : Set E) :
    momentW (shiftA s g m) (g/4) (rates s h) (touches B) 1 / normalization s g m h E ≤
      (Fintype.card B:ℝ) * incidentCost s C := by
  let c (i : E) := ind (i ∈ B) * h
  let r (i j : E) := ind (touches B (i,some j)) * rates s h (i,some j)
  let f (i : E) (u : Field E) := c i * budget i u
  let p (i j : E) (u : Field E) := r i j * (budget i u + budget j u)
  have hb := budget_bound hs hg h1 h0
  have hf (i : E) : Int s g m h (f i) := (hb i).1.mul _
  have hp (i j : E) : Int s g m h (p i j) := ((hb i).1.add (hb j).1).mul _
  have hr (i j : E) : 0 ≤ r i j := mul_nonneg (ind_nn _) (rates_nn hs hh.1 _)
  have hu (i : E) := norm_sum (hp i)
  have hv := norm_sum (fun i => (hf i).add (hu i).1)
  change normInt s g m h (fun u => sumObs (touches B) (rates s h) 0 0 u ^ 1) ≤ _
  refine (norm_mono hs hg (WInt.sumObs_pow _ (by positivity) _ _ _ _ _) hv.1 (fun u => ?_)).trans ?_
  · rw [pow_one,sumObs,Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fintype.sum_option]
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (pair_bound i j u) (hr i j))
    have ht : touches B (i,none) ↔ i ∈ B := by simp [touches]
    rw [ht, rates_none,source,show ind (i ∈ B) * (h / Real.sqrt 2) *
      (Real.sqrt 2 * spin u i 0) = c i * spin u i 0 by unfold c; field_simp]
    exact mul_le_mul_of_nonneg_left (external_bound i u) (mul_nonneg (ind_nn _) hh.1)
  rw [hv.2]
  have he (i : E) :
      normInt s g m h (fun u => f i u + ∑ j, p i j u) ≤
        ind (i ∈ B) * (2000000*C) + (∑ j, r i j) * (4000000*C) := by
    rw [norm_add (hf i) (hu i).1,(hu i).2,Finset.sum_mul]
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
    · unfold f
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (by
        exact (hb i).2) (mul_nonneg (ind_nn _) hh.1) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (ind_nn _) hh.2) (by positivity))
    unfold p
    rw [norm_mul,norm_add (hb i).1 (hb j).1]
    exact mul_le_mul_of_nonneg_left (by linarith [(hb i).2,(hb j).2]) (hr i j)
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
  have hsum : ∑ i : E, ind (i ∈ B) = (Fintype.card B:ℝ) := by
    simp [ind,Fintype.card_subtype]
  rw [hsum]
  unfold incidentCost r
  linarith only [mul_le_mul_of_nonneg_right (touch_sum hs hh.1 B)
    (show 0 ≤ 4000000*C by positivity)]

end
end ConformalQFT.Lattice.Uniqueness.Tangle
