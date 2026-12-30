import ConformalQFT.SpinBound

/-! Single-site integration by parts with the test `u * exp (u^2)`. -/

namespace ConformalQFT.Lattice.Griffiths
open MeasureTheory Set
open private S sq_le_S logW_upper obs_bound from ConformalQFT.GriffithsDensity
open private direction drift coord_deriv log_deriv from ConformalQFT.SpinBoundParts
noncomputable section

namespace SpinExp

variable {s g m h : ℝ} {E : Finset Site}

def G (s g m h : ℝ) (i : E) (t : Space E) := W s g m h t * Real.exp ((t i)^2)

def test (v : ℝ) := (1 + v^2) * Real.exp (v^2)

lemma test_pos (v : ℝ) : 0 < test v := by unfold test; positivity

def weighted (s g m h : ℝ) (i : E) (t : Space E) := W s g m h t * test (t i)

def correction (s g m h : ℝ) (i : E) (t : Space E) :=
  W s g m h t * ((drift s g m h i t * t i + (1 + 2*(t i)^2)) * Real.exp ((t i)^2))

private lemma monomial {n : ℕ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    (i : E) (x : Fin n → Site) : Integrable (fun t : Space E => G s g m h i t * obs E x t) := by
  obtain ⟨C, hC⟩ := logW_upper hs hg m h E (n+1)
  have hi : Integrable (fun t : Space E => ∏ j, Real.exp (-1 * (t j)^2)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ (y : ℝ) => Real.exp (-1 * y^2))
      fun _ => integrable_exp_neg_mul_sq one_pos
  refine (hi.const_mul (Real.exp C)).mono' ?_ (ae_of_all _ fun t => ?_)
  · have hw : Measurable (G s g m h i) := by unfold G W logW single; fun_prop
    exact (hw.mul (obs_measurable E x)).aestronglyMeasurable
  rw [norm_mul, G, W, ← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, neg_one_mul, ← sub_eq_add_neg]
  refine (mul_le_mul_of_nonneg_left (obs_bound x t) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc := hC t
  push_cast at hc
  change _ ≤ C - S t
  linarith only [hc, sq_le_S t i]

private lemma power_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (i : E) (k : ℕ) :
    Integrable (fun t : Space E => G s g m h i t * (t i)^k) := by
  simpa [obs, replace, i.property] using monomial hs hg m h i (fun _ : Fin k => i.val)

private lemma G_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (i : E) :
    Integrable (G s g m h i) := by
  simpa using power_int hs hg m h i 0

lemma weighted_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (i : E) :
    Integrable (weighted s g m h i) := by
  convert! (G_int hs hg m h i).add (power_int hs hg m h i 2) using 1
  funext t
  simp only [weighted, test, G, Pi.add_apply]
  ring

private lemma drift_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (i : E) :
    Integrable (fun t : Space E =>
      W s g m h t * drift s g m h i t * (t i * Real.exp ((t i)^2))) := by
  let P (j : E) (t : Space E) :=
    coupling s (i.val - j.val) * (G s g m h i t * (t i * t j))
  have hP (j : E) : Integrable (P j) := by
    have hmix : Integrable (fun t : Space E => G s g m h i t * (t i * t j)) := by
      simpa [obs, replace, Fin.prod_univ_two, i.property, j.property] using
        monomial hs hg m h i ![i.val,j.val]
    exact hmix.const_mul _
  have hp := power_int hs hg m h i
  have hsum := integrable_finsetSum Finset.univ fun j _ => hP j
  convert! ((hsum.add ((hp 1).const_mul h)).sub ((hp 2).const_mul (2 * A s g m))).sub
    ((hp 4).const_mul (4 * g)) using 1
  funext t
  have he : (∑ j, P j t) =
      G s g m h i t * (∑ j : E, coupling s (i.val-j.val) * t j) * t i := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by unfold P; ring
  simp only [Pi.add_apply, Pi.sub_apply, he, drift, G]
  ring

/-- The correction term is a total derivative. Keeping it together avoids
any need to normalize individual terms of the integration by parts. -/
lemma correction_zero (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (i : E) :
    Integrable (correction s g m h i) ∧ (∫ t, correction s g m h i t) = 0 := by
  let f (t : Space E) := t i * Real.exp ((t i)^2)
  let df (t : Space E) := (1 + 2*(t i)^2) * Real.exp ((t i)^2)
  have hd (t : Space E) : HasLineDerivAt ℝ f (df t) t (direction i) := by
    have hc : HasDerivAt (fun r : ℝ => (t + r • direction i) i) 1 0 := by
      simpa only [if_true] using coord_deriv t i i
    unfold HasLineDerivAt f df
    convert! hc.fun_mul (hc.fun_pow 2).exp using 1
    simp only [zero_smul, add_zero, one_mul, mul_one, Nat.reduceSub, pow_one]
    ring
  have hw (t : Space E) : HasLineDerivAt ℝ (W s g m h)
      (W s g m h t * drift s g m h i t) t (direction i) := by
    have hl := log_deriv s g m h t i
    unfold HasLineDerivAt at hl ⊢
    simpa only [W, zero_smul, add_zero] using hl.exp
  have hi : Integrable (fun t => W s g m h t * f t) := by
    convert! power_int hs hg m h i 1 using 1
    funext t
    unfold G f
    ring
  have hj : Integrable (fun t => W s g m h t * df t) := by
    convert! (G_int hs hg m h i).add ((power_int hs hg m h i 2).const_mul 2) using 1
    funext t
    simp only [Pi.add_apply, G, df]
    ring
  have hk := drift_int hs hg m h i
  have hb := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) (v := direction i)
    (f := W s g m h) (f' := fun t => W s g m h t * drift s g m h i t)
    (g := f) (g' := df) hk hj hi (fun t _ => hw t) (fun t _ => hd t)
  change (∫ t, W s g m h t * df t) = -∫ t, W s g m h t * drift s g m h i t * f t at hb
  have he : correction s g m h i = fun t =>
      W s g m h t * drift s g m h i t * f t + W s g m h t * df t := by
    funext t
    unfold correction f df
    ring
  rw [he]
  refine ⟨hk.add hj, ?_⟩
  rw [integral_add _ hj, hb, add_neg_cancel]
  exact hk

end SpinExp
end
end ConformalQFT.Lattice.Griffiths
