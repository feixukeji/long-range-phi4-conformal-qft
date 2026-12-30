import ConformalQFT.SpinExpParts

/-! The negative quartic term absorbs the quadratic cost of the interaction
and the derivative of the exponential test. -/

namespace ConformalQFT.Lattice.Griffiths.SpinExp
open MeasureTheory Set
open private drift from ConformalQFT.SpinBoundParts
open private row_bound from ConformalQFT.SpinBoundFourth
noncomputable section

variable {s g h H : ℝ} {E : Finset Site}

private lemma quartic_bound (hg : 0 < g) {R : ℝ} (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ z ≥ (0 : ℝ), (R * (1+z) - 4*g*z^2) * Real.exp z ≤ C := by
  let T := 1 + R / g
  have ht : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have ht' := zero_lt_one.trans_le ht
  refine ⟨R * (1 + T) * Real.exp T, by positivity, fun z hz => ?_⟩
  rcases le_total z T with h | h
  · have hu : R * (1+z) - 4*g*z^2 ≤ R * (1+T) :=
      (sub_le_self _ (by positivity)).trans (by gcongr)
    exact mul_le_mul hu (Real.exp_le_exp.mpr h) (Real.exp_pos _).le (by positivity)
  · have hr : R ≤ z * g := (div_le_iff₀ hg).mp
      ((le_add_of_nonneg_left one_pos.le : R / g ≤ T).trans h)
    have hu : R * (1+z) ≤ 4*g*z^2 := by
      calc
        _ ≤ R * (4*z) := mul_le_mul_of_nonneg_left (by linarith) hR.le
        _ ≤ z * g * (4*z) := mul_le_mul_of_nonneg_right hr (by positivity)
        _ = _ := by ring
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (Real.exp_pos _).le).trans
      (by positivity)

/-- Reserve one more unit than the total interaction strength, so that
the largest weighted moment can absorb all the neighbor terms. -/
private lemma local_bound (hg : 0 < g) (A H D : ℝ) (hD : 0 ≤ D) :
    ∃ C > (0 : ℝ), ∀ h ∈ Icc (0 : ℝ) H, ∀ u : ℝ,
      (D+1) * test u +
        (((h - 2*A*u - 4*g*u^3) * u + (1 + 2*u^2)) * Real.exp (u^2)) + D * test u ≤ C := by
  let R := 2*D + 4 + |H| + 2*|A|
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨C, hC, hc⟩ := quartic_bound hg hR
  refine ⟨C, hC, fun h hh u => ?_⟩
  have hu : h*u ≤ |H| * (1 + u^2) := by
    exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u-1)] : u ≤ 1 + u^2)
      hh.1).trans (mul_le_mul_of_nonneg_right (hh.2.trans (le_abs_self H)) (by positivity))
  have ha := mul_le_mul_of_nonneg_right (neg_le_abs A) (sq_nonneg u)
  have hp : (D+1) * (1+u^2) + ((h - 2*A*u - 4*g*u^3) * u + (1 + 2*u^2)) +
      D * (1+u^2) ≤ R * (1+u^2) - 4*g*(u^2)^2 := by
    unfold R
    linarith only [hu, ha, abs_nonneg A, sq_nonneg u]
  unfold test
  refine le_trans ?_ (hc (u^2) (sq_nonneg u))
  linarith only [mul_le_mul_of_nonneg_right hp (Real.exp_pos (u^2)).le]

private lemma mixed_bound (u v : ℝ) : v * u * Real.exp (u^2) ≤ test u + test v := by
  rcases le_total (v^2) (u^2) with h | h
  · apply le_add_of_le_of_nonneg _ (test_pos _).le
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (u-v)]) (Real.exp_pos _).le
  · apply le_add_of_nonneg_of_le (test_pos _).le
    exact mul_le_mul (by nlinarith [sq_nonneg (u-v)]) (Real.exp_le_exp.mpr h)
      (Real.exp_pos _).le (by positivity)

private lemma pair_nonneg (hs : s ∈ Ioo (0 : ℝ) 1) (i j : E) :
    0 ≤ coupling s (i.val-j.val) := by
  have h := J_nonneg hs i j
  unfold J at h
  linarith

private lemma interaction_bound (hs : s ∈ Ioo (0 : ℝ) 1) (i : E) (t : Space E) :
    (∑ j : E, coupling s (i.val-j.val) * t j) * t i * Real.exp ((t i)^2) ≤
      |kinetic s 0| * test (t i) + ∑ j : E, coupling s (i.val-j.val) * test (t j) := by
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right
    ((row_bound hs i).trans (le_abs_self _)) (test_pos _).le) _)
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc, mul_assoc, ← mul_assoc (t j), ← mul_add]
  exact mul_le_mul_of_nonneg_left (mixed_bound _ _) (pair_nonneg hs _ _)

private lemma pointwise (hs : s ∈ Ioo (0 : ℝ) 1) (m : ℝ) (i : E) (t : Space E)
    {C : ℝ} (hc : ∀ u : ℝ, (|kinetic s 0|+1) * test u +
        (((h - 2*A s g m*u - 4*g*u^3) * u + (1 + 2*u^2)) * Real.exp (u^2)) +
          |kinetic s 0| * test u ≤ C) :
    (|kinetic s 0|+1) * weighted s g m h i t + correction s g m h i t ≤
      C * W s g m h t + ∑ j : E, coupling s (i.val-j.val) * weighted s g m h j t := by
  have h₀ := hc (t i)
  have h₁ := interaction_bound hs i t
  have hw : 0 ≤ W s g m h t := (Real.exp_pos _).le
  have he : (∑ j : E, coupling s (i.val-j.val) * weighted s g m h j t) =
      W s g m h t * ∑ j : E, coupling s (i.val-j.val) * test (t j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [he]
  unfold weighted correction drift
  linarith only [mul_le_mul_of_nonneg_left h₀ hw, mul_le_mul_of_nonneg_left h₁ hw]

def integralTest (s g m h : ℝ) (i : E) := ∫ t, weighted s g m h i t

private lemma integrated (hs : s ∈ Ioo (0 : ℝ) 1) (hg : 0 < g) (m : ℝ) (i : E)
    {C : ℝ} (hc : ∀ u : ℝ, (|kinetic s 0|+1) * test u +
        (((h - 2*A s g m*u - 4*g*u^3) * u + (1 + 2*u^2)) * Real.exp (u^2)) +
          |kinetic s 0| * test u ≤ C) :
    (|kinetic s 0|+1) * integralTest s g m h i ≤ C * partition s g m h E +
      ∑ j : E, coupling s (i.val-j.val) * integralTest s g m h j := by
  obtain ⟨hcorr, hz⟩ := correction_zero hs hg m h i
  have hL := (weighted_int hs hg m h i).const_mul (|kinetic s 0|+1)
  have hW := (weight_integrable hs hg m h E).const_mul C
  have hI (j : E) := (weighted_int hs hg m h j).const_mul (coupling s (i.val-j.val))
  have hR := integrable_finsetSum Finset.univ fun j _ => hI j
  have hle := integral_mono (hL.add hcorr) (hW.add hR) (fun t => pointwise hs m i t hc)
  simp only [Pi.add_apply, integral_add hL hcorr, integral_add hW hR, hz, add_zero,
    integral_finsetSum _ (fun j _ => hI j), integral_const_mul] at hle
  exact hle

lemma uniform_bound (hs : s ∈ Ioo (0 : ℝ) 1) (hg : 0 < g) (m H : ℝ) :
    ∃ C > (0 : ℝ), ∀ h ∈ Icc (0 : ℝ) H, ∀ (E : Finset Site) (i : E),
      integralTest s g m h i ≤ C * partition s g m h E := by
  obtain ⟨C, hc, hC⟩ := local_bound hg (A s g m) H |kinetic s 0| (abs_nonneg _)
  refine ⟨C, hc, fun h hh E i => ?_⟩
  obtain ⟨k, -, hk⟩ := (Finset.univ : Finset E).exists_max_image
    (integralTest s g m h) ⟨i, Finset.mem_univ i⟩
  have hpos : 0 ≤ integralTest s g m h k :=
    integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (test_pos _).le
  have hsum : (∑ j : E, coupling s (k.val-j.val) * integralTest s g m h j) ≤
      |kinetic s 0| * integralTest s g m h k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((row_bound hs k).trans (le_abs_self _)) hpos)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hk j hj) (pair_nonneg hs _ _)
  linarith only [integrated hs hg m k (hC h hh), hsum, hk i (Finset.mem_univ _)]

end
end ConformalQFT.Lattice.Griffiths.SpinExp
