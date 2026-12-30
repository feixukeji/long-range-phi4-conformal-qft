import ConformalQFT.SpinUniquenessCorrelation

/-! Holley comparison for inhomogeneous fields, including an upper bound
by a translate of the zero-field law. The translation costs a cubic drift,
uniformly in the spin configuration. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec
open private Griffiths.row_bound from ConformalQFT.SpinBoundFourth

noncomputable section
set_option maxHeartbeats 1600000
variable {s g m : ℝ} {E : Finset Site} {b c : Space E}

def Z (s g m : ℝ) (b : Space E) := ∫ t, Real.exp (exponent s g m b t)

lemma Z_pos (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (b : Space E) :
    0 < Z s g m b := integral_exp_pos (density_int hs hg m b)

lemma expect (s g m : ℝ) (b : Space E) (f : Space E → ℝ) :
    (∫ t, f t ∂law s g m b) =
      (∫ t, Real.exp (exponent s g m b t) * f t) / Z s g m b := by
  rw [law, integral_tilted]
  simp only [Z, smul_eq_mul, div_mul_eq_mul_div, integral_div]

lemma uniform_exponent (s g m h : ℝ) (t : Space E) :
    exponent s g m (fun _ => h) t = logW s g m h t := by
  rw [exponent, logW, ← Finset.sum_add_distrib, logW]
  exact Finset.sum_congr rfl fun _ _ => by unfold single; ring

lemma uniform_law (s g m h : ℝ) (E : Finset Site) :
    law s g m (fun _ : E => h) = specification s g m h E 0 := by
  rw [free_density, law, funext (uniform_exponent s g m h)]

lemma negate (s g m : ℝ) (b : Space E) (f : Space E → ℝ) :
    (∫ t, f t ∂law s g m (-b)) = ∫ t, f (-t) ∂law s g m b := by
  have he (t : Space E) : exponent s g m (-b) (-t) = exponent s g m b t := by
    simp [exponent, logW, single, (show Even 4 from ⟨2,rfl⟩).neg_pow]
  rw [expect, expect, Z, Z, ← integral_neg_eq_self
    (fun t => Real.exp (exponent s g m (-b) t) * f t) volume,
    ← integral_neg_eq_self (fun t => Real.exp (exponent s g m (-b) t)) volume]
  simp_rw [he]

lemma coord_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (b : Space E) (i : E) :
    Integrable (fun t => t i) (law s g m b) := by
  rw [law, integrable_tilted_iff (density_int hs hg m b)]
  have hi : Integrable (fun t : Space E => W s g (m-1) 0 t * t i) := by
    simpa only [pow_one] using raw_int hs hg (m-1) 0 1 i
  refine (hi.norm.const_mul (Real.exp (∑ _ : E, (‖b‖^2 + variance s)))).mono' ?_
    (ae_of_all _ fun t => ?_)
  · exact (density_int hs hg m b).1.smul (measurable_pi_apply i).aestronglyMeasurable
  simp only [norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, W, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (majorizes s g m le_rfl t) (norm_nonneg _)

private lemma supermodular (hs : s ∈ Ioo (0:ℝ) 1) (g m : ℝ) (b x y : Space E) :
    exponent s g m b x + exponent s g m b y ≤
      exponent s g m b (x ⊓ y) + exponent s g m b (x ⊔ y) := by
  have h := SpinOrder.weight_order hs (le_refl 0) g m x y
  simp only [W, ← Real.exp_add, Real.exp_le_exp] at h
  unfold exponent
  rw [add_add_add_comm, add_add_add_comm (logW _ _ _ _ (x ⊓ y)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine add_le_add h (Finset.sum_le_sum fun i _ => ?_)
  simp only [Pi.inf_apply, Pi.sup_apply, ← add_mul, inf_add_sup, le_refl]

private lemma translate_diff (s g m : ℝ) (b c x y : Space E) (d : ℝ) :
    (exponent s g m c (y - fun _ => d) - exponent s g m b y) -
    (exponent s g m c (x - fun _ => d) - exponent s g m b x) =
      ∑ i, ((c i - b i + 2 * A s g m * d -
        (∑ j : E, coupling s (i.val - j.val)) * d) * (y i - x i) +
          g * (y i ^ 4 - (y i - d)^4 - (x i ^ 4 - (x i - d)^4))) := by
  have hp (t : Space E) (i j : E) :
      J s i j * (t i - d) * (t j - d) =
      J s i j * t i * t j - J s i j * t i * d - J s j i * t j * d + J s i j * d^2 := by
    rw [show J s j i = J s i j by rw [J,J,← coupling_even s (j.val-i.val),neg_sub]]
    ring
  have hswap (t : Space E) :
      (∑ i : E, ∑ j : E, J s j i * t j * d) = ∑ i : E, ∑ j : E, J s i j * t i * d :=
    Finset.sum_comm
  simp only [exponent, logW, Pi.sub_apply, hp, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hswap]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [single, Finset.sum_sub_distrib, Finset.sum_add_distrib, J, ← Finset.sum_mul,
    ← Finset.sum_div]
  ring

private lemma quartic_slope {x y d : ℝ} (h : x ≤ y) (hd : 0 ≤ d) :
    d^3 * (y-x) ≤ y^4 - (y-d)^4 - (x^4 - (x-d)^4) := by
  have he := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr h))
    (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg (x+y-d))) (sq_nonneg (y-x)))
  linarith only [he]

lemma shift_compare (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) {d : ℝ} (hd : 0 ≤ d)
    (hle : ∀ i, b i ≤ c i + (2 * A s g m - kinetic s 0) * d + g * d^3)
    (f : Space E → ℝ) (hf : Measurable f) (hm : Monotone f)
    (hb : ∃ C, ∀ t, |f t| ≤ C) :
    (∫ t, f t ∂law s g m b) ≤ ∫ t, f (t + fun _ => d) ∂law s g m c := by
  let D : Space E := fun _ => d
  let P := exponent s g m b
  let Q := fun t => exponent s g m c (t - D)
  have hmono : Monotone (fun t => Q t - P t) := by
    intro x y hxy
    rw [← sub_nonneg, translate_diff]
    refine Finset.sum_nonneg fun i _ => ?_
    have hi := mul_le_mul_of_nonneg_right (Griffiths.row_bound hs i) hd
    have hj := mul_le_mul_of_nonneg_right (show
        0 ≤ c i - b i + 2 * A s g m * d - (∑ j : E, coupling s (i.val - j.val)) * d +
          g * d^3 by linarith only [hi,hle i]) (sub_nonneg.mpr (hxy i))
    linarith only [hj, mul_le_mul_of_nonneg_left (quartic_slope (hxy i) hd) hg.le]
  have hsort (x y : Space E) : Real.exp (P x) * Real.exp (Q y) ≤
      Real.exp (P (x ⊓ y)) * Real.exp (Q (x ⊔ y)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h := hmono (le_sup_right (a := x) (b := y))
    change Q y - P y ≤ Q (x ⊔ y) - P (x ⊔ y) at h
    have h' : P x + P y ≤ P (x ⊓ y) + P (x ⊔ y) := supermodular hs g m b x y
    linarith only [h,h']
  have hh := SpinOrder.compare (fun t => Real.exp (P t)) (fun t => Real.exp (Q t)) f
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (density_int hs hg m b) ((density_int hs hg m c).comp_sub_right D) hsort hf hm hb
  rw [expect, expect, div_le_div_iff₀ (Z_pos hs hg m b) (Z_pos hs hg m c)]
  have he := integral_sub_right_eq_self
    (fun t => Real.exp (exponent s g m c t) * f (t + D)) D (μ := volume)
  simp only [sub_add_cancel] at he
  unfold Z
  rw [← he, ← integral_sub_right_eq_self (fun t => Real.exp (exponent s g m c t)) D]
  exact hh

lemma compare (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (hle : b ≤ c)
    (f : Space E → ℝ) (hf : Measurable f) (hm : Monotone f)
    (hb : ∃ C, ∀ t, |f t| ≤ C) :
    (∫ t, f t ∂law s g m b) ≤ ∫ t, f t ∂law s g m c := by
  have he : (fun _ : E => (0:ℝ)) = 0 := rfl
  simpa only [he, add_zero] using shift_compare (m := m) (b := b) (c := c) hs hg
    (le_refl 0) (fun i => by simpa using hle i) f hf hm hb

lemma shift_threshold (s : ℝ) (hg : 0 < g) (m : ℝ) :
    ∃ M ≥ (1:ℝ), ∀ d ≥ M, d^2 ≤ (2 * A s g m - kinetic s 0) * d + g * d^3 := by
  let K := |2 * A s g m - kinetic s 0|
  refine ⟨1 + (K+1)/g, le_add_of_nonneg_right (by unfold K; positivity), fun d hd => ?_⟩
  have hk : 0 ≤ K := abs_nonneg _
  have h1 : 1 ≤ d := (le_add_of_nonneg_right (by positivity : 0 ≤ (K+1)/g)).trans hd
  have hp : 0 ≤ d := zero_le_one.trans h1
  have ht := (div_le_iff₀ hg).mp ((le_add_of_nonneg_left zero_le_one).trans hd)
  have hl : -(2 * A s g m - kinetic s 0) ≤ K := neg_le_abs _
  nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg d),
    mul_le_mul_of_nonneg_right hl hp, mul_nonneg (mul_nonneg hk hp) (sub_nonneg.mpr h1)]

end
end ConformalQFT.Lattice.Uniqueness
