import ConformalQFT.SpinSharpSimon

/-! Aizenman–Barsky–Fernández inequality on a finite Ising network.
We cut at the component of the field vertex in two independent
replicas, then average the cut inequality. Both orientations of an
interaction are accounted for explicitly. -/

namespace ConformalQFT.Lattice.SpinSharp
open Finset
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type} [DecidableEq V] [Fintype V] {J : Bonds V} {A : Edges V}

def flux (J : Bonds V) (A : Edges V) (x g u v : V) : ℝ :=
  if u = g then 0 else corr J A v g ^ 2 * response J A x g u v

def flow (J : Bonds V) (A : Edges V) (x g u v : V) (T : Edges V) :=
  corr J A v g * boundary J A x g u v T

lemma flow_le (hj : ∀ e, 0 ≤ J e) (A : Edges V) (x g u v : V) :
    (∑ T ∈ A.powerset, flow J A x g u v T) ≤ flux J A x g u v * Z J A ^ 2 := by
  by_cases hu : u = g
  · subst u
    simp [flow, boundary, cut, flux]
  unfold flow
  rw [← mul_sum, flux, if_neg hu]
  exact (mul_le_mul_of_nonneg_left (boundary_le hj A x g u v) (corr_nn hj _ v g)).trans_eq
    (by ring)

private lemma flow_cut (J : Bonds V) (A T : Edges V) (x g u v : V) (hx : x ∉ part T g) :
    let D := (part T g)ᶜ
    side D u v (corr J (inside A D) x u * corr J A v g) * prob J T =
      flow J A x g u v T := by
  simp only [side, mem_compl, not_not, flow, boundary, cut, hx, not_false_eq_true, true_and]
  split <;> ring

private lemma apply_cut (hj : ∀ e, 0 ≤ J e) (A T : Edges V) (x g : V) :
    corr J A x g * prob J T ≤
      corr J A x g * (if x ∈ part T g then prob J T else 0) +
      ∑ e ∈ A, J e * (flow J A x g e.1 e.2 T + flow J A x g e.2 e.1 T) := by
  by_cases hx : x ∈ part T g
  · simp [hx, flow, boundary, cut]
  rw [if_neg hx, mul_zero, zero_add]
  have h := simon hj A (mem_compl.mpr hx) (show g ∉ (part T g)ᶜ by simp)
  refine (mul_le_mul_of_nonneg_right h (prob_nn hj T)).trans_eq ?_
  rw [sum_mul]
  exact sum_congr rfl fun e _ => by rw [mul_assoc, add_mul, flow_cut _ _ _ _ _ _ _ hx, flow_cut _ _ _ _ _ _ _ hx]

theorem abf (hj : ∀ e, 0 ≤ J e) (A : Edges V) (x g : V) :
    corr J A x g ≤ corr J A x g ^ 3 +
      ∑ e ∈ A, J e * (flux J A x g e.1 e.2 + flux J A x g e.2 e.1) := by
  apply (mul_le_mul_iff_left₀ (pow_pos (zpos J A) 2)).mp
  have h := sum_le_sum (s := A.powerset) fun T _ => apply_cut hj A T x g
  rw [← mul_sum, prob_total, sum_add_distrib, ← mul_sum, prob_hit, sum_comm] at h
  refine h.trans ?_
  rw [add_mul, sum_mul]
  refine add_le_add (le_of_eq (by ring)) (sum_le_sum fun e _ => ?_)
  rw [← mul_sum, sum_add_distrib, mul_assoc (J e), add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (flow_le hj A x g _ _) (flow_le hj A x g _ _)) (hj e)

lemma corr_self (J : Bonds V) (A : Edges V) (x : V) : corr J A x x = 1 := by
  rw [corr, div_eq_iff (zpos ..).ne', one_mul]
  simp only [total, spin_sq, mul_one, Z]

lemma response_comm (J : Bonds V) (A : Edges V) (x g u v : V) :
    response J A x g v u = response J A x g u v := by
  simp only [response, corr, mul_comm (spin _ v) (spin _ u)]

lemma flux_ghost (J : Bonds V) (A : Edges V) (x g u : V) (h : u ≠ g) :
    flux J A x g u g + flux J A x g g u = response J A x g u g := by
  simp [flux, h, corr_self]

lemma flux_le (hj : ∀ e, 0 ≤ J e) (A : Edges V) (x g u v : V) {R : ℝ}
    (hu : corr J A u g ≤ R) (hv : corr J A v g ≤ R) :
    flux J A x g u v + flux J A x g v u ≤
      2 * R^2 * response J A x g u v := by
  have h (p q : V) (hq : corr J A q g ≤ R) :
      flux J A x g p q ≤ R^2 * response J A x g p q := by
    unfold flux
    split
    · exact mul_nonneg (sq_nonneg _) (resp_nn hj _ _ _ _ _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (corr_nn hj A q g) hq 2) (resp_nn hj A _ _ _ _)
  exact (add_le_add (h u v hv) (h v u hu)).trans_eq (by rw [response_comm J A x g u v]; ring)

end
end ConformalQFT.Lattice.SpinSharp
