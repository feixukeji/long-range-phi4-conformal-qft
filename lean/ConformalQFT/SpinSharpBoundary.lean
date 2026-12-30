import ConformalQFT.SpinSharpCondition

/-! Boundary terms for the component containing the field vertex.
After switching at the outside endpoint, condition instead on the
component of the observation site. This produces the edge response. -/

namespace ConformalQFT.Lattice.SpinSharp
open Finset Griffiths
noncomputable section
set_option maxHeartbeats 1100000
variable {V : Type} [DecidableEq V] [Fintype V] {J : Bonds V} {A T : Edges V}
    {x g u v : V}

def prob (J : Bonds V) (T : Edges V) := mass J T (fun _ => 1)
lemma prob_nn (hj : ∀ e, 0 ≤ J e) (T : Edges V) : 0 ≤ prob J T :=
  mass_nn hj T (Good.const zero_le_one)

lemma prob_total (J : Bonds V) (A : Edges V) :
    (∑ T ∈ A.powerset, prob J T) = Z J A ^ 2 := expand_one J A

lemma prob_hit (J : Bonds V) (A : Edges V) (x g : V) :
    (∑ T ∈ A.powerset, if x ∈ part T g then prob J T else 0) = corr J A x g ^ 2 * Z J A ^ 2 := by
  have h (T : Edges V) :
      (if x ∈ part T g then prob J T else 0) = mass J T (fun p => left x g p * right x g p) := by
    split
    next hx =>
      rw [mass_switch J (part_symm.mp hx)]
      unfold prob
      congr 1
      funext p
      simp only [right, mul_mul_mul_comm (spin _ x) (spin _ g), spin_sq, one_mul]
    next hx =>
      symm
      exact flip_zero J (sealed_part T g) fun p => by
        simp only [left, right, turn_out _ hx, turn_in _ (self_part T g), mul_neg, neg_mul]
  simp only [h, left, right]
  rw [expand_mass J A (fun p => spin p x * spin p g) (fun p => spin p x * spin p g), corr,
    ← mul_pow, div_mul_cancel₀ _ (zpos _ _).ne', sq]

def cut (g x u v : V) (T : Edges V) :=
  x ∉ part T g ∧ u ∉ part T g ∧ v ∈ part T g

instance decCut (g x u v : V) (T : Edges V) : Decidable (cut g x u v T) := by
  unfold cut; infer_instance

def boundary (J : Bonds V) (A : Edges V) (x g u v : V) (T : Edges V) :=
  if cut g x u v T then corr J (inside A (part T g)ᶜ) x u * prob J T else 0

private lemma condition_ghost (J : Bonds V) (A : Edges V) (x g u v : V) :
    (∑ T ∈ A.powerset, boundary J A x g u v T) ≤
      ∑ T ∈ A.powerset, if cut g x u v T then mass J T (left x u) else 0 := by
  refine component_sum_le A g (fun T _ => ?_)
  have hc (U) (hU : U ∈ (inside A (part T g)ᶜ).powerset) :
      cut g x u v (core T g ∪ U) ↔ cut g x u v T := by
    unfold cut
    rw [part_extend g T A U hU]
  by_cases h : cut g x u v T
  · have h1 := sum_congr (s₁ := (inside A (part T g)ᶜ).powerset) rfl
      (fun U hU => show boundary J A x g u v (core T g ∪ U) =
        corr J (inside A (part T g)ᶜ) x u * prob J (core T g ∪ U) by
          rw [boundary, if_pos ((hc U hU).mpr h), part_extend g T A U hU])
    rw [h1, ← mul_sum]
    have he := outside_left J A T g (f := fun _ => 1) (fun _ _ => rfl) h.1 h.2.1
    simp only [outsideSum, mul_one] at he
    refine he.symm.le.trans (sum_le_sum fun U hU => ?_)
    rw [if_pos ((hc U hU).mpr h)]
  · apply sum_le_sum
    intro U hU
    simp only [boundary, if_neg (mt (hc U hU).mp h), le_refl]

private def turned (J : Bonds V) (x g u v : V) (T : Edges V) :=
  if cut x g v u T then mass J T (fun p => right v g p * (left x g p * left u v p)) else 0

private lemma switch_ghost (hj : ∀ e, 0 ≤ J e) (x g u v : V) (T : Edges V) :
    (if cut g x u v T then mass J T (left x u) else 0) ≤ turned J x g u v T := by
  have hn : 0 ≤ mass J T (fun p => right v g p * (left x g p * left u v p)) :=
    mass_nn hj T ((gr v g).mul ((gl x g).mul (gl u v)))
  unfold turned
  split
  next h =>
    have hg : g ∉ part T x := mt part_symm.mp h.1
    have hv : v ∉ part T x := by rw [part_symm, part_eq h.2.2]; exact h.1
    by_cases hu : u ∈ part T x
    · rw [if_pos (show cut x g v u T from ⟨hg,hv,hu⟩),
        ← mass_switch J (part_symm.mp h.2.2)]
      exact le_of_eq (congrArg (mass J T) (funext fun p => by
        unfold left
        linear_combination
          -spin p.1 x * spin p.1 u * (spin p.1 g)^2 * spin_sq p.1 v -
            spin p.1 x * spin p.1 u * spin_sq p.1 g))
    · rw [if_neg (show ¬cut x g v u T from fun h => hu h.2.2), separated_zero J T x u hu]
  · split <;> first | exact hn | exact le_rfl

private lemma condition_site (hj : ∀ e, 0 ≤ J e) (A : Edges V) (x g u v : V) :
    (∑ T ∈ A.powerset, turned J x g u v T) ≤
      corr J A v g * ∑ T ∈ A.powerset, respTerm J T x g u v := by
  rw [mul_sum]
  refine component_sum_le A x fun T _ => ?_
  let f := fun p : Duo V => left x g p * left u v p
  have hcut (U) (hU : U ∈ (inside A (part T x)ᶜ).powerset) :
      cut x g v u (core T x ∪ U) ↔ cut x g v u T := by
    unfold cut
    rw [part_extend x T A U hU]
  by_cases h : cut x g v u T
  · calc
      _ = outsideSum J A T x (fun p => right v g p * f p) :=
        sum_congr rfl fun U hU => if_pos ((hcut U hU).mpr h)
      _ = corr J (inside A (part T x)ᶜ) v g * outsideSum J A T x f :=
        outside_right J A T x (fun _ _ => rfl) h.2.1 h.1
      _ ≤ corr J A v g * outsideSum J A T x f :=
        mul_le_mul_of_nonneg_right (corr_mono hj (inside_sub ..) _ _)
          (outside_nn hj _ _ _ ((gl x g).mul (gl u v)))
      _ = _ := by
        unfold outsideSum
        rw [mul_sum]
        refine sum_congr rfl fun U hU => ?_
        rw [respTerm, part_extend x T A U hU, if_neg h.1]
  · refine sum_le_sum fun U hU => ?_
    rw [turned, if_neg (mt (hcut U hU).mp h)]
    exact mul_nonneg (corr_nn hj _ _ _) (term_nn hj _ _ _ _ _)

lemma boundary_le (hj : ∀ e, 0 ≤ J e) (A : Edges V) (x g u v : V) :
    (∑ T ∈ A.powerset, boundary J A x g u v T) ≤
      corr J A v g * (response J A x g u v * Z J A ^ 2) := by
  rw [← sum_resp]
  exact (condition_ghost J A x g u v).trans
    ((sum_le_sum fun T _ => switch_ghost hj x g u v T).trans (condition_site hj A x g u v))

end
end ConformalQFT.Lattice.SpinSharp
