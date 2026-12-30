import ConformalQFT.Griffiths
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Single-coordinate integration by parts in a finite free volume. We keep
the common partition function in all moment estimates. -/

namespace ConformalQFT.Lattice.Griffiths

open MeasureTheory Set

noncomputable section

variable {E : Finset Site} {s g m h : ℝ}

def raw (s g m h : ℝ) (k : ℕ) (i : E) :=
  ∫ t : Space E, W s g m h t * (t i)^k

def mixed (s g m h : ℝ) (i j : E) :=
  ∫ t : Space E, W s g m h t * (t i * t j)

lemma raw_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (k : ℕ) (i : E) :
    Integrable (fun t : Space E => W s g m h t * (t i)^k) := by
  simpa [obs, replace, i.property] using moment_integrable hs hg m h E (fun _ : Fin k => i.val)

lemma mixed_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (i j : E) :
    Integrable (fun t : Space E => W s g m h t * (t i * t j)) := by
  simpa [obs, replace, Fin.prod_univ_two, i.property, j.property] using
    moment_integrable hs hg m h E ![i.val, j.val]

private def direction (i : E) : Space E := Pi.single i 1

private def drift (s g m h : ℝ) (i : E) (t : Space E) :=
  (∑ j : E, coupling s (i.val - j.val) * t j) + h - 2 * A s g m * t i - 4 * g * (t i)^3

private lemma coord_deriv (t : Space E) (i j : E) :
    HasDerivAt (fun r : ℝ => (t + r • direction i) j) (if j = i then 1 else 0) 0 := by
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, direction, Pi.single_apply]
    using ((hasDerivAt_id' (0:ℝ)).mul_const (direction i j)).const_add (t j)

private lemma log_deriv (s g m h : ℝ) (t : Space E) (i : E) :
    HasLineDerivAt ℝ (logW s g m h) (drift s g m h i t) t (direction i) := by
  let X (j : E) (r : ℝ) := (t + r • direction i) j
  have X0 (j : E) : X j 0 = t j := by simp [X]
  have dX (j : E) : HasDerivAt (X j) (if j = i then 1 else 0) 0 := coord_deriv t i j
  let P (j k : E) := (if j = i then J s j k * t k else 0) +
      (if k = i then J s j k * t j else 0)
  let Q (j : E) := if j = i then h - 2 * A s g m * t j - 4 * g * (t j)^3 else 0
  have dP (j k : E) : HasDerivAt (fun r => J s j k * X j r * X k r) (P j k) 0 := by
    convert! ((dX j).const_mul (J s j k)).fun_mul (dX k) using 1
    simp only [P, X0, mul_ite, ite_mul, mul_zero, zero_mul, mul_one]
  have dQ (j : E) : HasDerivAt (fun r => single s g m h (X j r)) (Q j) 0 := by
    convert! ((((dX j).const_mul h).add_const (B s g m)).fun_sub
      (((dX j).fun_pow 2).const_mul (A s g m))).fun_sub
        (((dX j).fun_pow 4).const_mul g) using 1
    by_cases hj : j = i <;> simp [Q, hj, X0]
    ring
  have hd : HasDerivAt (fun r : ℝ => logW s g m h (t + r • direction i))
      (∑ j : E, ((∑ k : E, P j k) + Q j)) 0 := by
    exact HasDerivAt.fun_sum fun j _ =>
      (HasDerivAt.fun_sum fun k _ => dP j k).fun_add (dQ j)
  have he : (∑ j : E, ((∑ k : E, P j k) + Q j)) = drift s g m h i t := by
    simp only [P, Q, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j k : E => if j = i then J s j k * t k else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hJ (j : E) : J s j i = J s i j := by
      rw [J, J, ← coupling_even s (i.val - j.val), neg_sub]
    simp_rw [hJ, ← Finset.sum_add_distrib]
    have eq (j : E) : J s i j * t j + J s i j * t j = coupling s (i.val-j.val) * t j := by
      unfold J; ring
    simp_rw [eq, drift]
    ring
  rw [he] at hd
  exact hd

private lemma deriv_integral (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (i : E) :
    let F (t : Space E) := W s g m h t * drift s g m h i t * t i
    Integrable F ∧ (∫ t, F t) =
      (∑ j : E, coupling s (i.val - j.val) * mixed s g m h i j) + h * raw s g m h 1 i -
        2 * A s g m * raw s g m h 2 i - 4 * g * raw s g m h 4 i := by
  let P (j : E) (t : Space E) := coupling s (i.val - j.val) * (W s g m h t * (t i * t j))
  let Q (k : ℕ) (t : Space E) := W s g m h t * (t i)^k
  have hP (j : E) : Integrable (P j) := (mixed_int hs hg m h i j).const_mul _
  have hQ (k : ℕ) : Integrable (Q k) := raw_int hs hg m h k i
  have hsum := integrable_finsetSum Finset.univ fun j _ => hP j
  have h1 : Integrable (fun t => (∑ j, P j t) + h * Q 1 t) := hsum.add ((hQ 1).const_mul _)
  have h2 : Integrable (fun t => (∑ j, P j t) + h * Q 1 t - 2 * A s g m * Q 2 t) :=
    h1.sub ((hQ 2).const_mul _)
  have he : (fun t => W s g m h t * drift s g m h i t * t i) =
      fun t => (∑ j, P j t) + h * Q 1 t - 2 * A s g m * Q 2 t - 4 * g * Q 4 t := by
    funext t
    unfold drift P Q
    have hp : (∑ j : E, coupling s (i.val-j.val) * (W s g m h t * (t i * t j))) =
        W s g m h t * (∑ j : E, coupling s (i.val-j.val) * t j) * t i := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hp]
    ring
  dsimp only
  rw [he]
  refine ⟨h2.sub ((hQ 4).const_mul _), ?_⟩
  rw [integral_sub h2 ((hQ 4).const_mul _), integral_sub h1 ((hQ 2).const_mul _),
    integral_add hsum ((hQ 1).const_mul _), integral_finsetSum _ (fun j _ => hP j)]
  simp only [P, Q, integral_const_mul, raw, mixed]

/-- Integration by parts with the coordinate `t i` and the Gibbs density. -/
lemma fourth_identity (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ) (i : E) :
    4 * g * raw s g m h 4 i = partition s g m h E +
      (∑ j : E, coupling s (i.val - j.val) * mixed s g m h i j) + h * raw s g m h 1 i -
        2 * A s g m * raw s g m h 2 i := by
  have hd (t : Space E) : HasLineDerivAt ℝ (W s g m h)
      (W s g m h t * drift s g m h i t) t (direction i) := by
    have hl := log_deriv s g m h t i
    unfold HasLineDerivAt at hl ⊢
    simpa only [W, zero_smul, add_zero] using hl.exp
  have hi : Integrable (fun t : Space E => W s g m h t * t i) := by
    simpa only [pow_one] using raw_int hs hg m h 1 i
  obtain ⟨hdi, he⟩ := deriv_integral hs hg m h i
  have hp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) (v := direction i)
    (f := W s g m h) (f' := fun t => W s g m h t * drift s g m h i t)
    (g := fun t => t i) (g' := fun _ => 1)
    hdi ((weight_integrable hs hg m h E).mul_const 1) hi (fun t _ => hd t)
    (fun t _ => by simpa only [HasLineDerivAt, if_true] using coord_deriv t i i)
  change (∫ t : Space E, W s g m h t * 1) = -∫ t, W s g m h t * drift s g m h i t * t i at hp
  simp only [mul_one, he] at hp
  unfold partition
  linarith

end
end ConformalQFT.Lattice.Griffiths
