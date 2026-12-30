import ConformalQFT.Kinetic
import ConformalQFT.SpinFieldBound

/-! The lazy walk has mean square displacement `n/2`. Rescaling the
squared distance by `n` gives a bound for its moment of order `3/2`. -/

namespace ConformalQFT.Lattice
open MeasureTheory Set Filter Topology ConformalPhi4

private lemma axis_square (i : Fin 3) : ‖embed (axis i)‖^2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [embed, axis, Pi.single_apply]

private lemma walk_pair_second (n : ℕ)
    (ih : HasSum (fun z => walk n z * ‖embed z‖^2) ((n:ℝ)/2)) (i : Fin 3) :
    HasSum (fun z => (walk n (z + axis i) + walk n (z - axis i)) * ‖embed z‖^2)
      ((n:ℝ) + 2) := by
  let f (z : Site) := walk n z * ‖embed (z - axis i)‖^2
  let g (z : Site) := walk n z * ‖embed (z + axis i)‖^2
  have hp (z : Site) : 0 ≤ f z := mul_nonneg (walk_nonneg _ _) (sq_nonneg _)
  have hq (z : Site) : 0 ≤ g z := mul_nonneg (walk_nonneg _ _) (sq_nonneg _)
  have h : HasSum (fun z => f z + g z) ((n:ℝ) + 2) := by
    have ht := (ih.add (walk_sum n)).mul_left 2
    rw [show 2 * ((n:ℝ)/2 + 1) = (n:ℝ)+2 by ring] at ht
    refine ht.congr_fun fun z => ?_
    have ha : embed (z + axis i) = embed z + embed (axis i) := by
      ext j; exact Int.cast_add _ _
    have hs : embed (z - axis i) = embed z - embed (axis i) := by
      ext j; exact Int.cast_sub _ _
    unfold f g
    rw [ha, hs, ← mul_add, add_comm (‖embed z - embed (axis i)‖^2),
      parallelogram_law_with_norm ℝ, axis_square]
    ring
  have hf : Summable f := Summable.of_nonneg_of_le hp
    (fun z => le_add_of_nonneg_right (hq z)) h.summable
  have hg : Summable g := Summable.of_nonneg_of_le hq
    (fun z => le_add_of_nonneg_left (hp z)) h.summable
  rw [← (hf.hasSum.add hg.hasSum).unique h]
  refine (((Equiv.addRight (axis i)).hasSum_iff.mpr hf.hasSum).add
    ((Equiv.subRight (axis i)).hasSum_iff.mpr hg.hasSum)).congr_fun fun z => ?_
  change _ = f (z + axis i) + g (z - axis i)
  unfold f g
  rw [add_sub_cancel_right, sub_add_cancel, add_mul]

theorem walk_second (n : ℕ) :
    HasSum (fun z => walk n z * ‖embed z‖^2) ((n:ℝ)/2) := by
  induction n with
  | zero =>
    have h (z : Site) : walk 0 z * ‖embed z‖^2 = 0 := by
      by_cases hz : z = 0
      · rw [hz, show embed 0 = 0 by ext i; simp [embed], norm_zero]; simp
      · simp [hz]
    simp only [h, Nat.cast_zero, zero_div]
    exact hasSum_zero
  | succ n ih =>
    have ht := (ih.mul_left (1/2)).add ((hasSum_sum (s := Finset.univ)
      (fun i _ => walk_pair_second n ih i)).mul_left (1/12))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    rw [Nat.cast_succ, show ((n:ℝ)+1)/2 = 1/2 * (n/2:ℝ) + 1/12 * ((3:ℕ) * ((n:ℝ)+2)) by
      push_cast; ring]
    refine ht.congr_fun fun z => ?_
    rw [walk_succ, add_mul, mul_assoc, mul_assoc, Finset.sum_mul]

private lemma distance_weight_le {N : ℝ} (hN : 1 ≤ N) (z : Site) :
    (1 + (distance z:ℝ))^(3/2:ℝ) ≤ N^(3/4:ℝ) / N * (3*N + 18*‖embed z‖^2) := by
  have hn := zero_lt_one.trans_le hN
  let u := (1 + (distance z:ℝ))^2 / N
  have hu : 0 ≤ u := by unfold u; positivity
  have he : u^(3/4:ℝ) ≤ 1 + u := by
    rcases le_total u 1 with h | h
    · exact (Real.rpow_le_one hu h (by norm_num)).trans (le_add_of_nonneg_right hu)
    · exact (Real.rpow_le_self_of_one_le h (by norm_num)).trans (le_add_of_nonneg_left zero_le_one)
  have hd : (1 + (distance z:ℝ))^2 ≤ 2*N + 18*‖embed z‖^2 := by
    have hi := pow_le_pow_left₀ (Nat.cast_nonneg _) (SpinField.distance_le z) 2
    nlinarith [sq_nonneg ((distance z:ℝ) - 1)]
  calc
    _ = N^(3/4:ℝ) * u^(3/4:ℝ) := by
      rw [← Real.mul_rpow hn.le hu, show N*u = (1 + (distance z:ℝ))^2 from
        mul_div_cancel₀ _ hn.ne', ← Real.rpow_two, ← Real.rpow_mul (by positivity)]
      norm_num
    _ ≤ N^(3/4:ℝ) * (1+u) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = N^(3/4:ℝ) / N * (N + (1 + (distance z:ℝ))^2) := by unfold u; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem walk_moment {n : ℕ} (hn : 1 ≤ n) :
    let f := fun z => walk n z * (1 + (distance z:ℝ))^(3/2:ℝ)
    Summable f ∧ (∑' z, f z) ≤ 12 * (n:ℝ)^(3/4:ℝ) := by
  intro f
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  let A := (n:ℝ)^(3/4:ℝ) / n
  let g (z : Site) := A * (3*n*walk n z + 18*(walk n z * ‖embed z‖^2))
  have hg : HasSum g (12 * (n:ℝ)^(3/4:ℝ)) := by
    have h := (((walk_sum n).mul_left (3*(n:ℝ))).add ((walk_second n).mul_left 18)).mul_left A
    rw [show A * (3*(n:ℝ)*1 + 18*((n:ℝ)/2)) = 12 * (n:ℝ)^(3/4:ℝ) by
      unfold A; field_simp; ring] at h
    exact h
  have he (z : Site) : f z ≤ g z := by
    refine (mul_le_mul_of_nonneg_left (distance_weight_le hn' z) (walk_nonneg n z)).trans_eq ?_
    unfold g A
    ring
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun z => mul_nonneg (walk_nonneg n z) (by positivity)) he hg.summable
  exact ⟨hf, (hf.tsum_le_tsum he hg.summable).trans_eq hg.tsum_eq⟩

end ConformalQFT.Lattice
