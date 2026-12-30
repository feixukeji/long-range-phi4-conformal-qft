import ConformalQFT.SpinUniquenessBonds
import ConformalQFT.SpinUniquenessOrder

/-! Identification of the field and zero-field copies after the
orthogonal change of variables. Directed bonds use half the coupling. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology Griffiths
open private Griffiths.preserves from ConformalQFT.GriffithsSigns
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} {E : Finset Site}

def duo (u : Field V) : (V → ℝ) × (V → ℝ) := (fun v => spin u v 0, fun v => spin u v 1)

lemma duo_preserving (V : Type) [Fintype V] :
    MeasurePreserving (duo (V := V)) volume (volume.prod volume) := by
  have hp : MeasurePreserving (fun v : Plane => (split v 0,split v 1)) volume volume :=
    (volume_preserving_piFinTwo (fun _ => ℝ)).comp (Griffiths.preserves split split_twice)
  have h := volume_preserving_pi (ι := V) (α' := fun _ => Plane) (β' := fun _ => ℝ × ℝ)
    (f := fun _ v => (split v 0,split v 1)) (fun _ => hp)
  exact (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ V).comp h

lemma duo_embedding (V : Type) [Fintype V] : MeasurableEmbedding (duo (V := V)) := by
  let inv (x : (V → ℝ) × (V → ℝ)) : Field V :=
    fun v => split (fun i => if i = 0 then x.1 v else x.2 v)
  have hi : Function.LeftInverse inv duo := by
    intro u
    funext v
    have h : (fun i : Bit => if i = 0 then (duo u).1 v else (duo u).2 v) = split (u v) := by
      funext i
      rcases bit_cases i with rfl|rfl <;> simp [duo,spin]
    unfold inv
    rw [h,split_twice _]
  have hj : Function.RightInverse inv duo := by
    intro x
    have he (v : V) : split (inv x v) = (fun i => if i = 0 then x.1 v else x.2 v) := split_twice _
    ext v <;> simp [duo,spin,he]
  have hm : Measurable inv := by
    apply measurable_pi_lambda
    intro v
    refine split.continuous_of_finiteDimensional.measurable.comp
      (measurable_pi_lambda _ fun i => ?_)
    by_cases h : i = 0 <;> simp only [h,if_true,if_false] <;> fun_prop
  exact (show Field V ≃ᵐ ((V → ℝ) × (V → ℝ)) from
    ⟨⟨duo,inv,hi,hj⟩,(duo_preserving V).measurable,hm⟩).measurableEmbedding

def strength (s h : ℝ) (e : Bond E) :=
  match e.2 with
  | none => h / Real.sqrt 2
  | some j => J s e.1 j

lemma strength_nn {s h : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hh : 0 ≤ h) (e : Bond E) :
    0 ≤ strength s h e := by
  rcases e with ⟨i,_|j⟩
  · exact div_nonneg hh (Real.sqrt_nonneg _)
  · exact J_nonneg hs i j

def interaction [Fintype V] (κ : Bond V → ℝ) (u : Field V) :=
  ∑ e, κ e * factor e 0 0 u

def fullWeight [Fintype V] (a : V → ℝ) (g : ℝ) (κ : Bond V → ℝ) (u : Field V) :=
  weight a g u * Real.exp (interaction κ u)

def prefactor (s g m : ℝ) (E : Finset Site) := Real.exp (∑ _ : E, 2 * B s g m)

lemma strength_row (s h : ℝ) (u : Field E) (i : E) :
    (∑ j : Option E, strength s h (i,j) * factor (i,j) 0 0 u) =
      h * spin u i 0 + ∑ j, J s i j *
        (spin u i 0 * spin u j 0 + spin u i 1 * spin u j 1) := by
  rw [Fintype.sum_option,source]
  simp only [ordinary,strength]
  congr 1
  field_simp

lemma weight_formula (s g m h : ℝ) (u : Field E) :
    W s g m h (duo u).1 * W s g m 0 (duo u).2 =
    prefactor s g m E * fullWeight (fun _ => A s g m / 2) (g/4) (strength s h) u := by
  have hsplit (v : Plane) : density (A s g m / 2) (g/4) v =
      original (A s g m) g (split v) := (split_density _ _ _).symm
  unfold W prefactor fullWeight weight interaction
  simp_rw [hsplit, original,← Real.exp_sum,← Real.exp_add,Fintype.sum_prod_type,
    strength_row,logW,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp :
      (∑ j, J s i j * (duo u).1 i * (duo u).1 j) +
      (∑ j, J s i j * (duo u).2 i * (duo u).2 j) =
        ∑ j, J s i j * (spin u i 0 * spin u j 0 + spin u i 1 * spin u j 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [duo]; ring
  rw [add_add_add_comm, hp]
  simp only [duo,spin,single]
  ring

lemma dual_integral (s g m h : ℝ) (F G : Space E → ℝ) :
    prefactor s g m E *
      (∫ u : Field E, fullWeight (fun _ => A s g m / 2) (g/4) (strength s h) u *
        (F (duo u).1 * G (duo u).2)) =
      (∫ t, W s g m h t * F t) * (∫ t, W s g m 0 t * G t) := by
  rw [← integral_prod_mul (fun t => W s g m h t * F t) (fun t => W s g m 0 t * G t),
    ← (duo_preserving E).integral_comp (duo_embedding E),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [mul_mul_mul_comm (W _ _ _ _ _) (F _),weight_formula,mul_assoc]

lemma dual_partition (s g m h : ℝ) (E : Finset Site) :
    prefactor s g m E *
      (∫ u : Field E, fullWeight (fun _ => A s g m / 2) (g/4) (strength s h) u) =
      Griffiths.partition s g m h E * Griffiths.partition s g m 0 E := by
  simpa only [mul_one,Griffiths.partition] using
    dual_integral s g m h (fun _ : Space E => 1) (fun _ => 1)

end
end ConformalQFT.Lattice.Uniqueness.Tangle
