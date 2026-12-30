import ConformalQFT.SpinSharpSigns

/-! Switching on a component and monotonicity of two-point functions.
The derivative of a spin product with respect to an edge weight is
represented by the terms where the first two sites are separated. -/

namespace ConformalQFT.Lattice.SpinSharp
open Finset Griffiths
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [DecidableEq V] {J : Bonds V} {A T : Edges V}
    {S : Finset V} {x y u v : V}

def turn (S : Finset V) (p : Config V) : Config V := fun x => if x ∈ S then -p x else p x

lemma turn_twice (S : Finset V) (p : Config V) : turn S (turn S p) = p := by
  ext i
  by_cases hi : i ∈ S <;> simp [turn, hi]

lemma turn_in (p : Config V) (h : x ∈ S) : spin (turn S p) x = -spin p x := by
  simp [spin, turn, h]

lemma turn_out (p : Config V) (h : x ∉ S) : spin (turn S p) x = spin p x := by
  simp [spin, turn, h]

lemma turn_edge (p : Config V) {e : V × V} (h : e.1 ∈ S ↔ e.2 ∈ S) :
    edge (turn S p) e = edge p e := by
  unfold edge
  by_cases he : e.1 ∈ S
  · rw [turn_in p he, turn_in p (h.mp he), neg_mul_neg]
  · rw [turn_out p he, turn_out p (mt h.mpr he)]

lemma turn_active (J : Bonds V) (h : Sealed T S) (p : Duo V) :
    active J T (turn S p.1, p.2) = active J T p := by
  exact prod_congr rfl fun e he => by simp only [inc, turn_edge _ (h e he)]

variable [Fintype V]

lemma flip_zero (J : Bonds V) (h : Sealed T S) {f : Duo V → ℝ}
    (hf : ∀ p, f (turn S p.1, p.2) = -f p) : mass J T f = 0 := by
  let R (p : Duo V) := (turn S p.1, p.2)
  have hi : Function.Involutive R := fun p => Prod.ext (turn_twice _ _) rfl
  have he : mass J T f = -mass J T f := by
    unfold mass
    rw [← sum_neg_distrib]
    refine Fintype.sum_bijective R hi.bijective _ _ fun p => ?_
    unfold R
    rw [turn_active J h p, hf p, mul_neg, neg_neg]
  linarith

lemma mass_swap (J : Bonds V) (T : Edges V) (f : Duo V → ℝ) :
    mass J T f = mass J T (fun p => f p.swap) := by
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
  change active J T p * f p = active J T p.swap * f p
  refine congrArg (· * f p) (prod_congr rfl fun e _ => ?_)
  simp only [inc, Prod.fst_swap, Prod.snd_swap, add_comm]

lemma mass_switch (J : Bonds V) (h : y ∈ part T x) (f : Duo V → ℝ) :
    mass J T (fun p => left x y p * f p) = mass J T (fun p => right x y p * f p) := by
  refine sum_congr rfl fun p _ => ?_
  by_cases ha : active J T p = 0
  · simp [ha]
  simp only [left_right J T p ha h]

def respTerm (J : Bonds V) (T : Edges V) (x y u v : V) :=
  if y ∈ part T x then 0 else mass J T (fun p => left x y p * left u v p)

lemma term_eq (J : Bonds V) (T : Edges V) (x y u v : V) :
    respTerm J T x y u v = mass J T (fun p => left x y p * left u v p) -
      mass J T (fun p => left x y p * right u v p) := by
  unfold respTerm
  split
  next h =>
    rw [mass_switch J h, mass_swap J T (fun p => right x y p * left u v p)]
    exact (sub_self _).symm
  next h =>
    have hz : mass J T (fun p => left x y p * right u v p) = 0 :=
      flip_zero J (sealed_part T x) fun p => by
        simp only [left, right, turn_in _ (self_part T x), turn_out _ h, neg_mul]
    rw [hz, sub_zero]

lemma sum_resp (J : Bonds V) (A : Edges V) (x y u v : V) :
    (∑ T ∈ A.powerset, respTerm J T x y u v) = response J A x y u v * Z J A ^ 2 := by
  simp only [term_eq, left, right]
  rw [sum_sub_distrib, expand_left J A (fun p => spin p x * spin p y * (spin p u * spin p v)),
    expand_mass J A (fun p => spin p x * spin p y) (fun p => spin p u * spin p v)]
  unfold response corr
  have := zpos J A
  field_simp

lemma term_nn (hj : ∀ e, 0 ≤ J e) (T : Edges V) (x y u v : V) :
    0 ≤ respTerm J T x y u v := by
  unfold respTerm
  split
  · exact le_rfl
  exact mass_nn hj T ((gl x y).mul (gl u v))

lemma resp_nn (hj : ∀ e, 0 ≤ J e) (A : Edges V) (x y u v : V) :
    0 ≤ response J A x y u v := by
  apply nonneg_of_mul_nonneg_left _ (pow_pos (zpos J A) 2)
  rw [← sum_resp]
  exact sum_nonneg fun T _ => term_nn hj T x y u v

lemma resp_same (J : Bonds V) (A : Edges V) (x y u : V) :
    response J A x y u y = corr J A x u - corr J A x y * corr J A u y := by
  unfold response corr
  have he (p : Config V) :
      spin p x * spin p y * (spin p u * spin p y) = spin p x * spin p u := by
    rw [mul_mul_mul_comm, spin_sq, mul_one]
  simp_rw [he]

omit [Fintype V] in
lemma wt_insert (J : Bonds V) {e : V × V} (he : e ∉ A) (p : Config V) :
    wt J (insert e A) p =
      (Real.cosh (J e) + Real.sinh (J e) * edge p e) * wt J A p := by
  unfold wt
  rw [prod_insert he, Real.cosh_eq, Real.sinh_eq]
  have hq : edge p e ^ 2 = 1 := by rw [edge, mul_pow, sq, sq, spin_sq, spin_sq, one_mul]
  rcases sq_eq_one_iff.mp hq with h|h <;> rw [h] <;> simp only [mul_neg, mul_one] <;> ring

lemma corr_insert (hj : ∀ e, 0 ≤ J e) (A : Edges V) (e : V × V) (x y : V) :
    corr J A x y ≤ corr J (insert e A) x y := by
  by_cases he : e ∈ A
  · rw [insert_eq_of_mem he]
  have hc (f : Config V → ℝ) :
      total J (insert e A) f = Real.cosh (J e) * total J A f +
        Real.sinh (J e) * total J A (fun p => f p * edge p e) := by
    unfold total
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by rw [wt_insert J he]; ring
  have hz : Z J (insert e A) = Real.cosh (J e) * Z J A +
      Real.sinh (J e) * total J A (fun p => edge p e) := by
    simpa only [one_mul, mul_one, total, Z] using hc (fun _ => 1)
  have hd := resp_nn hj A x y e.1 e.2
  unfold response corr at hd
  have hp := zpos J A
  field_simp at hd
  unfold corr
  rw [div_le_div_iff₀ hp (zpos _ _), hz, hc]
  unfold edge
  have hs : 0 ≤ Real.sinh (J e) := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self (hj e)))) zero_le_two
  simp only [mul_assoc] at hd ⊢
  linarith only [mul_le_mul_of_nonneg_left hd hs]

lemma corr_mono (hj : ∀ e, 0 ≤ J e) (h : T ⊆ A) (x y : V) :
    corr J T x y ≤ corr J A x y := by
  have aux (B : Edges V) : corr J T x y ≤ corr J (B ∪ T) x y := by
    induction B using Finset.induction_on with
    | empty => simp
    | insert e B _ ih =>
      rw [insert_union]
      exact ih.trans (corr_insert hj _ e _ _)
  simpa only [union_eq_left.mpr h] using aux A

end
end ConformalQFT.Lattice.SpinSharp
