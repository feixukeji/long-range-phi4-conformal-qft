import ConformalQFT.SpinUniquenessPressure

/-! Surface cost of a polynomial exterior envelope. Each displacement `z`
crosses the cube boundary from at most `6 * distance z * side^2` sites. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec SpinTemper
noncomputable section
set_option maxHeartbeats 1400000
variable {s g m K : ℝ} {n : ℕ} {E : Finset Site}

def side (n : ℕ) : ℝ := 2*(n:ℝ) + 1
def scale (n : ℕ) : ℝ := side n ^ (3/8 : ℝ)
def mass (s : ℝ) := ∑' z, weightedJ s (3/2) z
def cross (s : ℝ) (E : Finset Site) (x z : Site) :=
  if x-z ∈ E then 0 else weightedJ s (3/8) z
def boundary (s K : ℝ) (n : ℕ) (E : Finset Site) (i : E) :=
  3*K * scale n * ∑' z, cross s E i.val z

lemma side_one (n : ℕ) : 1 ≤ side n := le_add_of_nonneg_left (by positivity)
lemma side_pos (n : ℕ) : 0 < side n := zero_lt_one.trans_le (side_one n)
lemma scale_one (n : ℕ) : 1 ≤ scale n := Real.one_le_rpow (side_one n) (by norm_num)
lemma scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (scale_one n)
lemma cube_real (n : ℕ) : ((cube n).card : ℝ) = side n ^ 3 := by
  simp [card_cube,side]

lemma mass_nn (hs : s ∈ Ioo (3/4:ℝ) 1) : 0 ≤ mass s :=
  tsum_nonneg (weightedJ_nn hs _)

lemma cross_nn (hs : s ∈ Ioo (3/4:ℝ) 1) (E : Finset Site) (x z : Site) :
    0 ≤ cross s E x z := by
  unfold cross
  split
  · exact le_rfl
  · exact weightedJ_nn hs _ _

lemma cross_le (hs : s ∈ Ioo (3/4:ℝ) 1) (E : Finset Site) (x z : Site) :
    cross s E x z ≤ weightedJ s (3/2) z := by
  unfold cross
  split
  · exact weightedJ_nn hs _ _
  · exact mul_le_mul_of_nonneg_left (w_mono (by norm_num) z) (coupling_nn hs z)

lemma cross_sum (hs : s ∈ Ioo (3/4:ℝ) 1) (E : Finset Site) (x : Site) :
    Summable (cross s E x) :=
  Summable.of_nonneg_of_le (cross_nn hs E x) (cross_le hs E x) (summableJ hs le_rfl)

lemma boundary_nn (hs : s ∈ Ioo (3/4:ℝ) 1) (hK : 0 ≤ K) (n : ℕ) (E : Finset Site) :
    0 ≤ boundary s K n E :=
  fun _ => mul_nonneg (mul_nonneg (by positivity) (scale_pos _).le) (tsum_nonneg (cross_nn hs _ _))

lemma boundary_le (hs : s ∈ Ioo (3/4:ℝ) 1) (hK : 0 ≤ K) (n : ℕ) (i : E) :
    boundary s K n E i ≤ 3*K * scale n * mass s :=
  mul_le_mul_of_nonneg_left ((cross_sum hs E i.val).tsum_le_tsum (cross_le hs E i.val)
    (summableJ hs le_rfl)) (mul_nonneg (by positivity) (scale_pos n).le)

lemma boundary_field (hs : s ∈ Ioo (3/4:ℝ) 1) (hK : 0 ≤ K)
    {σ : Spin} (hb : ∀ z, |σ z| ≤ K * w (3/8) z)
    (hE : E ⊆ cube (2*n)) (i : E) :
    |field s 0 E σ i| ≤ boundary s K n E i := by
  have hw : w (3/8) i.val ≤ 3 * scale n := by
    have hd : (distance i.val : ℝ) ≤ 6 * n := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        show (i.val j).natAbs ≤ 2*n by have := mem_cube.mp (hE i.property) j; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,smul_eq_mul] at h
      exact_mod_cast (show distance i.val ≤ 6 * n by unfold distance; omega)
    have hn := side_pos n
    refine (Real.rpow_le_rpow (by positivity)
      (show 1 + (distance i.val : ℝ) ≤ 3 * side n by unfold side; linarith)
      (by norm_num : (0:ℝ) ≤ 3/8)).trans ?_
    rw [Real.mul_rpow (by norm_num) hn.le]
    have hl : (3:ℝ)^(3/8:ℝ) ≤ 3 := by
      simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
        (by norm_num : (3/8:ℝ) ≤ 1))
    exact mul_le_mul_of_nonneg_right hl (scale_pos _).le
  let e := Equiv.subLeft i.val
  have ht := ((cross_sum hs E i.val).comp_injective e.injective).mul_left (3*K * scale n)
  have hh (y : Site) : ‖outside s E σ i.val y‖ ≤ 3*K * scale n * cross s E i.val (e y) := by
    change _ ≤ _ * cross s E i.val (i.val-y)
    rw [cross, sub_sub_cancel]
    by_cases hy : y ∈ E
    · simp [outside,hy]
    rw [if_neg hy]
    refine (outside_le hs (by norm_num) hK hb E i.val y).trans
      (mul_le_mul_of_nonneg_right ?_ (weightedJ_nn hs _ _))
    linarith only [mul_le_mul_of_nonneg_left hw hK]
  have hu := Summable.of_norm_bounded ht hh
  rw [field,zero_add,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hu.norm).trans ((hu.norm.tsum_le_tsum hh ht).trans_eq ?_)
  rw [tsum_mul_left,e.tsum_eq,boundary]

private lemma crossing_count (n : ℕ) (z : Site) :
    (((cube n).filter fun x => x-z ∉ cube n).card : ℝ) ≤
      6 * side n ^ 2 * (1 + (distance z : ℝ)) := by
  let S := (cube n).filter fun x => x-z ∉ cube n
  have hn := side_pos n
  have hd : 0 ≤ (distance z : ℝ) := by positivity
  by_cases hz : distance z ≤ n
  · have hsub : S ⊆ cube n \ cube (n - distance z) := by
      intro x hx
      obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_sdiff.mpr ⟨hx,fun hi => hy (mem_cube.mpr fun j => ?_)⟩
      have hj := mem_cube.mp hi j
      have hdj : (z j).natAbs ≤ distance z := Finset.single_le_sum
        (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [Pi.sub_apply]
      omega
    have hsub' := SpinStates.cube_mono (Nat.sub_le n (distance z))
    refine (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsub)).trans ?_
    rw [Finset.card_sdiff_of_subset hsub',Nat.cast_sub (Finset.card_le_card hsub'),cube_real,cube_real]
    have he : side n - side (n-distance z) = 2 * distance z := by
      unfold side
      rw [Nat.cast_sub hz]
      ring
    let a := side n
    let b := side (n-distance z)
    have hb : 0 < b := side_pos _
    have ha : b ≤ a := by unfold b a; linarith
    have hl : a^2 + a*b + b^2 ≤ 3*a^2 := by nlinarith
    calc
      _ = (a-b) * (a^2 + a*b + b^2) := by unfold a b; ring
      _ ≤ (a-b) * (3*a^2) := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha)
      _ ≤ _ := by unfold a b; rw [he]; nlinarith [sq_nonneg (side n)]
  · refine (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_filter_le _ _)).trans ?_
    rw [cube_real]
    have hl : (n:ℝ) ≤ distance z := Nat.cast_le.mpr (le_of_not_ge hz)
    have he : side n ≤ 6 * (1 + (distance z : ℝ)) := by unfold side; linarith
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (side n))]

private lemma crossing_sum (hs : s ∈ Ioo (3/4:ℝ) 1) (n : ℕ) (z : Site) :
    (∑ x ∈ cube n, cross s (cube n) x z) ≤ 6 * side n ^ 2 * weightedJ s (3/2) z := by
  have he : (∑ x ∈ cube n, cross s (cube n) x z) =
      (((cube n).filter fun x => x-z ∉ cube n).card : ℝ) * weightedJ s (3/8) z := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by simp [cross,ite_not]
  rw [he]
  refine (mul_le_mul_of_nonneg_right (crossing_count n z) (weightedJ_nn hs _ _)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [weightedJ, weightedJ, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (coupling_nn hs _)
  have ht := w_mono (by norm_num : (1:ℝ)+3/8 ≤ 3/2) z
  simpa only [w,Real.rpow_add (show 0 < 1+(distance z:ℝ) by positivity),Real.rpow_one] using ht

theorem boundary_total (hs : s ∈ Ioo (3/4:ℝ) 1) (hK : 0 ≤ K) (n : ℕ) :
    (∑ i : cube n, boundary s K n (cube n) i) ≤
      3*K * scale n * (6 * side n ^ 2 * mass s) := by
  unfold boundary
  rw [← Finset.mul_sum, Finset.sum_coe_sort (cube n) (fun x => ∑' z, cross s (cube n) x z)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (scale_pos n).le)
  rw [← Summable.tsum_finsetSum (fun x _ => cross_sum hs (cube n) x),mass,← tsum_mul_left]
  have h := (summableJ hs le_rfl).mul_left (6 * side n ^ 2)
  refine Summable.tsum_le_tsum (crossing_sum hs n) ?_ h
  exact Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => cross_nn hs _ _ _)
    (crossing_sum hs n) h

end
end ConformalQFT.Lattice.Uniqueness
