import ConformalQFT.SpinBoundParts

/-! A fourth moment estimate independent of the free volume and of the field
in `[0,1]`. Young's inequality absorbs the maximal second moment. -/

namespace ConformalQFT.Lattice

open MeasureTheory Set

namespace Griffiths

variable {s g h : ℝ} {E : Finset Site}

private lemma row_bound (hs : s ∈ Ioo (0:ℝ) 1) (i : E) :
    (∑ j : E, coupling s (i.val - j.val)) ≤ kinetic s 0 := by
  let f (j : E) := i.val - j.val
  have hf : Function.Injective f := fun j k he => Subtype.ext (sub_right_inj.mp he)
  have hp := (ferromagnetic hs).2.2
  rw [← hp.tsum_eq]
  have hc (z : Site) : 0 ≤ coupling s z := by
    by_cases hz : z = 0
    · simp [hz, coupling]
    · exact ((ferromagnetic hs).1 z hz).le
  simpa only [Finset.sum_image hf.injOn] using
    hp.summable.sum_le_tsum (Finset.univ.image f) (fun z _ => hc z)

private lemma raw_sq_nonneg (s g m h : ℝ) (i : E) : 0 ≤ raw s g m h 2 i :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private lemma mixed_le (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (i j : E) :
    2 * mixed s g m h i j ≤ raw s g m h 2 i + raw s g m h 2 j := by
  rw [mixed, raw, raw, ← integral_const_mul, ← integral_add
    (raw_int hs hg m h 2 i) (raw_int hs hg m h 2 j)]
  refine integral_mono ((mixed_int hs hg m h i j).const_mul _)
    ((raw_int hs hg m h 2 i).add (raw_int hs hg m h 2 j)) fun t => ?_
  simp only [← mul_add, mul_left_comm (2:ℝ) (W s g m h t)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (t i - t j)]) (Real.exp_pos _).le

private lemma field_le (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (hh : h ∈ Icc (0:ℝ) 1)
    (i : E) : h * raw s g m h 1 i ≤ partition s g m h E + raw s g m h 2 i := by
  rw [raw, partition, raw, ← integral_const_mul, ← integral_add
    (weight_integrable hs hg m h E) (raw_int hs hg m h 2 i)]
  refine integral_mono ((raw_int hs hg m h 1 i).const_mul _)
    ((weight_integrable hs hg m h E).add (raw_int hs hg m h 2 i)) fun t => ?_
  have hsq : h^2 ≤ 1 := pow_le_one₀ hh.1 hh.2
  have hp : 0 ≤ W s g m h t := (Real.exp_pos _).le
  simp only [pow_one, mul_left_comm h (W s g m h t)]
  nlinarith [mul_nonneg hp (show 0 ≤ 1 + (t i)^2 - h * t i by
    nlinarith [sq_nonneg (h - t i), sq_nonneg (t i)])]

private lemma raw_young (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h K : ℝ) (i : E) :
    K * raw s g m h 2 i ≤ 2*g * raw s g m h 4 i + K^2 / (8*g) * partition s g m h E := by
  rw [raw, raw, partition, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((raw_int hs hg m h 4 i).const_mul _) ((weight_integrable hs hg m h E).const_mul _)]
  refine integral_mono ((raw_int hs hg m h 2 i).const_mul _)
    (((raw_int hs hg m h 4 i).const_mul _).add ((weight_integrable hs hg m h E).const_mul _))
    fun t => ?_
  have he : K * (t i)^2 - 2*g * (t i)^4 ≤ K^2 / (8*g) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (4*g*(t i)^2 - K)]
  have hp : 0 ≤ W s g m h t := (Real.exp_pos _).le
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left he hp]

noncomputable def momentCoeff (s g m : ℝ) := |kinetic s 0| + 1 + 2 * |A s g m|

lemma raw_fourth_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (hh : h ∈ Icc (0:ℝ) 1)
    (k : E) :
    2*g * raw s g m h 4 k ≤ (2 + (momentCoeff s g m)^2 / (8*g)) * partition s g m h E := by
  have hne : (Finset.univ : Finset E).Nonempty := ⟨k, Finset.mem_univ k⟩
  obtain ⟨i, _, h4⟩ := Finset.univ.exists_max_image (raw s g m h 4) hne
  obtain ⟨j, _, h2⟩ := Finset.univ.exists_max_image (raw s g m h 2) hne
  have hm (y : E) : raw s g m h 2 y ≤ raw s g m h 2 j := h2 y (Finset.mem_univ _)
  have ht : (∑ y : E, coupling s (i.val - y.val) * mixed s g m h i y) ≤
      |kinetic s 0| * raw s g m h 2 j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((row_bound hs i).trans (le_abs_self _))
      (raw_sq_nonneg s g m h j))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ?_
    · linarith [mixed_le hs hg m h i y, hm i, hm y]
    · have := J_nonneg hs i y
      unfold J at this
      linarith
  have ha : -(2 * A s g m) * raw s g m h 2 i ≤ 2 * |A s g m| * raw s g m h 2 j :=
    mul_le_mul (by linarith [neg_le_abs (A s g m)]) (hm i) (raw_sq_nonneg _ _ _ _ _) (by positivity)
  have hstep : 4*g * raw s g m h 4 i ≤
      2 * partition s g m h E + momentCoeff s g m * raw s g m h 2 j := by
    rw [fourth_identity hs hg]
    unfold momentCoeff
    linarith only [ht, field_le hs hg m hh i, hm i, ha]
  have hmax (y : E) := mul_le_mul_of_nonneg_left (h4 y (Finset.mem_univ _)) (by positivity : 0 ≤ 2*g)
  linarith only [hstep, raw_young hs hg m h (momentCoeff s g m) j, hmax j, hmax k]

end Griffiths

open Griffiths

theorem fourth_bound {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) :
    ∃ C > (0:ℝ), ∀ h ∈ Icc (0:ℝ) 1, ∀ (E : Finset Site) (x : Site),
      (∫ σ, σ x ^ 4 ∂finiteLaw s g m h E) ≤ C := by
  refine ⟨(2 + (momentCoeff s g m)^2 / (8*g)) / (2*g), by positivity, fun h hh E x => ?_⟩
  have he := law_moment s g m h E (fun _ : Fin 4 => x)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, moment, obs] at he
  rw [he]
  by_cases hx : x ∈ E
  · simp only [replace, dif_pos hx]
    rw [div_le_div_iff₀ (partition_pos hs hg m h E) (by positivity), mul_comm _ (2*g)]
    exact raw_fourth_bound hs hg m hh ⟨x, hx⟩
  · simp only [replace, dif_neg hx, Pi.zero_apply, zero_pow (by decide : (4:ℕ) ≠ 0),
      mul_zero, integral_zero, zero_div]
    positivity

end ConformalQFT.Lattice
