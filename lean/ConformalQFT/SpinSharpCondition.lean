import ConformalQFT.SpinSharpSwitch

/-! Conditional two-point functions in the component expansion. Outside
the selected component one copy can be exchanged with an independent
spin configuration on the remaining vertices. -/

namespace ConformalQFT.Lattice.SpinSharp
open Finset Griffiths
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V] [Fintype V] {J : Bonds V} {A T : Edges V}
    {S : Finset V} {x y u v : V}

def blend (S : Finset V) (p q : Config V) : Config V :=
  fun i => if i ∈ S then p i else q i

omit [Fintype V] in
lemma spin_blend_in (p q : Config V) (hx : x ∈ S) : spin (blend S p q) x = spin p x := by
  simp [spin, blend, hx]

omit [Fintype V] in
lemma spin_blend_out (p q : Config V) (hx : x ∉ S) : spin (blend S p q) x = spin q x := by
  simp [spin, blend, hx]

lemma blend_active (J : Bonds V) (T : Edges V) (x : V) (p : Duo V) (q : Config V) :
    active J (core T x) (blend (part T x) p.1 q, p.2) = active J (core T x) p := by
  refine prod_congr rfl fun e he => ?_
  obtain ⟨_,h₁,h₂⟩ := mem_inside.mp he
  simp only [inc, edge, spin_blend_in _ _ h₁, spin_blend_in _ _ h₂]

lemma blend_wt (J : Bonds V) (A : Edges V) (S : Finset V) (p q : Config V) :
    wt J (inside A Sᶜ) (blend S p q) = wt J (inside A Sᶜ) q := by
  refine prod_congr rfl fun e he => ?_
  obtain ⟨_,h₁,h₂⟩ := mem_inside.mp he
  simp only [edge, spin_blend_out _ _ (mem_compl.mp h₁), spin_blend_out _ _ (mem_compl.mp h₂)]

def outsideSum (J : Bonds V) (A T : Edges V) (x : V) (f : Duo V → ℝ) :=
  ∑ U ∈ (inside A (part T x)ᶜ).powerset, mass J (core T x ∪ U) f

lemma outside_eq (J : Bonds V) (A T : Edges V) (x : V) (f : Duo V → ℝ) :
    let B := inside A (part T x)ᶜ
    outsideSum J A T x f =
      ∑ p, active J (core T x) p * (wt J B p.1 * wt J B p.2) * f p := by
  intro B
  unfold outsideSum mass
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_mul, ← expand, mul_sum]
  refine congrArg (· * _) (sum_congr rfl fun U hu => ?_)
  exact prod_union (core_disjoint x T A U hu)

private def exchange (S : Finset V) (p : Duo V × Config V) : Duo V × Config V :=
  ((blend S p.1.1 p.2, p.1.2), blend S p.2 p.1.1)

omit [Fintype V] in
private lemma exchange_twice (S : Finset V) : Function.Involutive (exchange S) := by
  rintro ⟨⟨p,q⟩,r⟩
  simp only [exchange, Prod.mk.injEq, and_true]
  constructor <;> funext i <;> by_cases hi : i ∈ S <;> simp [blend, hi]

lemma outside_left (J : Bonds V) (A T : Edges V) (x : V) {f : Duo V → ℝ}
    (hf : ∀ p : Duo V, ∀ q, f (blend (part T x) p.1 q, p.2) = f p)
    {u v : V} (hu : u ∉ part T x) (hv : v ∉ part T x) :
    outsideSum J A T x (fun p => left u v p * f p) =
      corr J (inside A (part T x)ᶜ) u v * outsideSum J A T x f := by
  unfold corr
  rw [div_mul_eq_mul_div, eq_div_iff (zpos _ _).ne', outside_eq, outside_eq]
  rw [mul_comm (total ..)]
  unfold total Z
  rw [sum_mul_sum, sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (exchange (part T x)) (exchange_twice _).bijective _ _
    (fun p => ?_)
  simp only [exchange, blend_active, blend_wt, hf, spin_blend_out _ _ hu,
    spin_blend_out _ _ hv, left]
  ring

lemma outside_right (J : Bonds V) (A T : Edges V) (x : V) {f : Duo V → ℝ}
    (hf : ∀ p : Duo V, ∀ q, f (p.1, blend (part T x) p.2 q) = f p)
    {u v : V} (hu : u ∉ part T x) (hv : v ∉ part T x) :
    outsideSum J A T x (fun p => right u v p * f p) =
      corr J (inside A (part T x)ᶜ) u v * outsideSum J A T x f := by
  have hs (k : Duo V → ℝ) :
      outsideSum J A T x k = outsideSum J A T x (fun p => k p.swap) :=
    sum_congr rfl fun _ _ => mass_swap _ _ _
  rw [hs, hs f]
  exact outside_left J A T x (f := fun p => f p.swap) (fun p q => hf p.swap q) hu hv

lemma outside_nn (hj : ∀ e, 0 ≤ J e) (A T : Edges V) (x : V) {f : Duo V → ℝ} (hf : Good 1 f) :
    0 ≤ outsideSum J A T x f :=
  sum_nonneg fun _ _ => mass_nn hj _ hf

lemma separated_zero (J : Bonds V) (T : Edges V) (x y : V) (h : y ∉ part T x) :
    mass J T (left x y) = 0 :=
  flip_zero J (sealed_part T x) fun p => by
    simp only [left, turn_in _ (self_part T x), turn_out _ h, neg_mul]

lemma turned_zero (J : Bonds V) (T : Edges V) (x y u v : V)
    (hy : y ∉ part T x) (hu : u ∉ part T x) (hv : v ∉ part T x) :
    mass J T (fun p => left x y p * left u v p) = 0 :=
  flip_zero J (sealed_part T x) fun p => by
    simp only [left, turn_in _ (self_part T x), turn_out _ hy, turn_out _ hu, turn_out _ hv, neg_mul]

end
end ConformalQFT.Lattice.SpinSharp
