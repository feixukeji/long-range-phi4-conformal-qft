import ConformalQFT.SpinSharpGraph

/-! Finite Ising expansions. Each occupied edge carries the full
exponential minus its constant term. In the doubled system its factor
vanishes wherever the two replicas disagree on the edge product. -/

namespace ConformalQFT.Lattice.SpinSharp
open Finset Griffiths
noncomputable section
set_option maxHeartbeats 1000000

section Positive
variable {G : Type} [CommGroup G] [Fintype G] {f : G → ℝ}

private lemma good_series {v : ℕ → G → ℝ} (hv : ∀ n, Good 1 (v n))
    (h : ∀ e, HasSum (fun n => v n e) (f e)) : Good 1 f := by
  intro u hu χ
  have hs : HasSum (fun n => ∑ e, χ (1 * e) * (v n e * u e))
      (∑ e, χ (1 * e) * (f e * u e)) := by
    exact hasSum_sum fun e _ => ((h e).mul_right _).mul_left _
  rw [← hs.tsum_eq]
  exact tsum_nonneg fun n => hv n _ hu χ

private lemma exps (x : ℝ) : HasSum (fun n : ℕ => x^n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma tails (x : ℝ) :
    HasSum (fun n : ℕ => x^(n+1) / (n+1).factorial) (Real.exp x - 1) := by
  simpa using (hasSum_nat_add_iff' 1).mpr (exps x)

lemma good_tail (hf : Good 1 f) : Good 1 (fun e => Real.exp (f e) - 1) := by
  refine good_series (v := fun n e => f e ^ (n+1) / (n+1).factorial) ?_ (fun e => tails _)
  exact fun n => ((hf.pow (n+1)).mul (Good.const (by positivity :
    0 ≤ ((n+1).factorial : ℝ)⁻¹))).congr fun _ => (div_eq_mul_inv ..).symm

lemma good_excess (hf : Good 1 f) :
    Good 1 (fun e => f e * Real.exp (f e) - (Real.exp (f e) - 1)) := by
  refine good_series (v := fun n e => f e * (f e ^ n / n.factorial) -
    f e ^ (n+1) / (n+1).factorial) ?_ (fun e => ((exps _).mul_left _).sub (tails _))
  intro n
  refine ((hf.pow (n+1)).mul (Good.const (by positivity :
    0 ≤ (n:ℝ) / (n+1).factorial))).congr fun e => ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

end Positive

abbrev Config (V : Type) := V → ℤˣ
abbrev Duo (V : Type) := Config V × Config V
abbrev Bonds (V : Type) := V × V → ℝ

variable {V : Type}

def spin (p : Config V) (x : V) : ℝ := ((p x : ℤ) : ℝ)

lemma spin_sq (p : Config V) (x : V) : spin p x * spin p x = 1 := by
  exact (Int.cast_mul ..).symm.trans (congrArg Int.cast
    (congrArg (fun u : ℤˣ => (u:ℤ)) (Int.units_mul_self (p x))) |>.trans (by simp))

def edge (p : Config V) (e : V × V) := spin p e.1 * spin p e.2
def wt (J : Bonds V) (A : Edges V) (p : Config V) :=
  ∏ e ∈ A, Real.exp (J e * edge p e)

def inc (J : Bonds V) (e : V × V) (p : Duo V) :=
  Real.exp (J e * (edge p.1 e + edge p.2 e)) - 1
def active (J : Bonds V) (T : Edges V) (p : Duo V) := ∏ e ∈ T, inc J e p
def left (x y : V) (p : Duo V) := spin p.1 x * spin p.1 y
def right (x y : V) (p : Duo V) := spin p.2 x * spin p.2 y

variable [Fintype V] [DecidableEq V]

def total (J : Bonds V) (A : Edges V) (f : Config V → ℝ) := ∑ p, wt J A p * f p
def Z (J : Bonds V) (A : Edges V) := ∑ p, wt J A p
def corr (J : Bonds V) (A : Edges V) (x y : V) :=
  total J A (fun p => spin p x * spin p y) / Z J A
def response (J : Bonds V) (A : Edges V) (x y u v : V) :=
  total J A (fun p => spin p x * spin p y * (spin p u * spin p v)) / Z J A -
    corr J A x y * corr J A u v
def mass (J : Bonds V) (T : Edges V) (F : Duo V → ℝ) := ∑ p, active J T p * F p

variable {J : Bonds V} {T A : Edges V} {x y u v : V}

lemma zpos (J : Bonds V) (A : Edges V) : 0 < Z J A :=
  sum_pos (fun _ _ => prod_pos (fun _ _ => Real.exp_pos _)) univ_nonempty

omit [Fintype V] [DecidableEq V] in
lemma expand (J : Bonds V) (A : Edges V) (p : Duo V) :
    (∑ T ∈ A.powerset, active J T p) = wt J A p.1 * wt J A p.2 := by
  unfold active
  rw [← prod_add_one]
  simp only [inc, sub_add_cancel, mul_add, Real.exp_add, prod_mul_distrib, wt]

lemma expand_mass (J : Bonds V) (A : Edges V) (f g : Config V → ℝ) :
    (∑ T ∈ A.powerset, mass J T (fun p => f p.1 * g p.2)) = total J A f * total J A g := by
  unfold mass
  rw [sum_comm]
  simp only [← sum_mul, expand, mul_mul_mul_comm (wt J A _) (wt J A _)]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul, total]

lemma expand_left (J : Bonds V) (A : Edges V) (f : Config V → ℝ) :
    (∑ T ∈ A.powerset, mass J T (fun p => f p.1)) = total J A f * Z J A := by
  simpa only [mul_one, total, Z] using expand_mass J A f (fun _ => 1)

lemma expand_one (J : Bonds V) (A : Edges V) :
    (∑ T ∈ A.powerset, mass J T (fun _ => 1)) = Z J A ^ 2 := by
  simpa only [total, mul_one, Z, sq] using expand_left J A (fun _ => 1)

omit [Fintype V] [DecidableEq V] in
lemma gs {G : Type} [CommGroup G] [Fintype G] (π : G →* Config V) (x : V) :
    Good 1 (fun p => spin (π p) x) := by
  let χ : G →* ℝ := {
    toFun p := spin (π p) x
    map_one' := by simp [spin]
    map_mul' p q := by simp [spin] }
  simpa only [mul_one] using! good_character (a := (1:G)) χ 1 (by simp) (by simp)

lemma gl (x y : V) : Good 1 (left x y) := by
  unfold left
  exact (gs (MonoidHom.fst (Config V) (Config V)) x).mul
    (gs (MonoidHom.fst (Config V) (Config V)) y)

lemma gr (x y : V) : Good 1 (right x y) := by
  unfold right
  exact (gs (MonoidHom.snd (Config V) (Config V)) x).mul
    (gs (MonoidHom.snd (Config V) (Config V)) y)

omit [Fintype V] [DecidableEq V] in
lemma gw {G : Type} [CommGroup G] [Fintype G] (π : G →* Config V)
    (hj : ∀ e, 0 ≤ J e) (A : Edges V) : Good 1 (fun p => wt J A (π p)) :=
  Good.prod A (fun e p => Real.exp (J e * edge (π p) e)) fun e =>
    ((Good.const (hj e)).mul ((gs π e.1).mul (gs π e.2))).exp

lemma ga (hj : ∀ e, 0 ≤ J e) (T : Edges V) : Good 1 (active J T) :=
  Good.prod T (inc J) fun e =>
    good_tail ((Good.const (hj e)).mul ((gl e.1 e.2).add (gr e.1 e.2)))

lemma mass_nn (hj : ∀ e, 0 ≤ J e) (T : Edges V) {F : Duo V → ℝ} (hf : Good 1 F) :
    0 ≤ mass J T F := ((ga hj T).mul hf).sum_nonneg

lemma corr_nn (hj : ∀ e, 0 ≤ J e) (A : Edges V) (x y : V) : 0 ≤ corr J A x y :=
  div_nonneg (((gw (MonoidHom.id _) hj A).mul
    ((gs (MonoidHom.id _) x).mul (gs (MonoidHom.id _) y))).sum_nonneg) (zpos J A).le

lemma left_right (J : Bonds V) (T : Edges V) (p : Duo V) (ha : active J T p ≠ 0)
    (hxy : y ∈ part T x) : left x y p = right x y p := by
  let S := univ.filter fun i => spin p.1 x * spin p.1 i = spin p.2 x * spin p.2 i
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _, by rw [spin_sq, spin_sq]⟩
  have hS : Sealed T S := by
    intro e he
    have h : edge p.1 e = edge p.2 e := by
      by_contra hn
      have hq (s : Config V) : edge s e ^ 2 = 1 := by
        rw [edge, mul_pow, sq, sq, spin_sq, spin_sq, one_mul]
      have hz := (sq_eq_sq_iff_eq_or_eq_neg.mp ((hq p.1).trans (hq p.2).symm)).resolve_left hn
      apply ha
      exact prod_eq_zero he (by simp [inc, hz])
    have hn : edge p.1 e ≠ 0 := fun hz => by
      apply ha
      exact prod_eq_zero he (by simp [inc, ← h, hz])
    have heq (s : Config V) :
        spin s x * spin s e.1 * edge s e = spin s x * spin s e.2 := by
      rw [edge, mul_assoc, ← mul_assoc (spin s e.1), spin_sq, one_mul]
    simp only [S, mem_filter, mem_univ, true_and]
    rw [← heq p.1, ← heq p.2, ← h, mul_left_inj' hn]
  exact (mem_filter.mp (mem_part.mp hxy S hS hx)).2

end
end ConformalQFT.Lattice.SpinSharp
