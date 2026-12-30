import ConformalQFT.SpinExp
import ConformalQFT.SpinMonotone
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! Holley comparison for continuous spins. For two configurations, average
over all coordinate swaps. At fixed unordered pairs of values the comparison
is on a finite Boolean lattice, including when some coordinates agree. -/

namespace ConformalQFT.Lattice.SpinOrder
open MeasureTheory Set Griffiths
open private Griffiths.preserves from ConformalQFT.GriffithsSigns
noncomputable section

variable {E : Finset Site}

private abbrev Mask (E : Finset Site) := E → Bool

private def exchange (a : Mask E) : PairSpace E →ₗ[ℝ] PairSpace E where
  toFun t := (fun i => if a i then t.1 i else t.2 i,
    fun i => if a i then t.2 i else t.1 i)
  map_add' t u := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split <;> rfl
  map_smul' c t := by
    ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply] <;>
      split <;> rfl

private lemma exchange_twice (a : Mask E) : Function.Involutive (exchange a) := by
  intro t
  ext i <;> cases h : a i <;> simp [exchange, h]

private def pick (u v : ℝ) (a : Bool) := if a then max u v else min u v

private lemma pick_mono (u v : ℝ) : Monotone (pick u v) := by
  intro a b h
  cases a <;> cases b
  · exact le_rfl
  · exact min_le_max
  · exact (by decide : ¬ true ≤ false) h |>.elim
  · exact le_rfl

private def select (t : PairSpace E) (a : Mask E) (i : E) := pick (t.1 i) (t.2 i) (a i)

private def rev (a : Mask E) : Mask E := fun i => !(a i)

private lemma rev_twice : Function.Involutive (rev (E := E)) := by
  intro a
  funext i
  simp [rev]

private lemma select_mono (t : PairSpace E) : Monotone (select t) :=
  fun _ _ hab i => pick_mono _ _ (hab i)

private lemma select_inf (t : PairSpace E) (a b : Mask E) :
    select t (a ⊓ b) = select t a ⊓ select t b := by
  funext i
  exact (pick_mono (t.1 i) (t.2 i)).map_min (a := a i) (b := b i)

private lemma select_sup (t : PairSpace E) (a b : Mask E) :
    select t (a ⊔ b) = select t a ⊔ select t b := by
  funext i
  exact (pick_mono (t.1 i) (t.2 i)).map_max (a := a i) (b := b i)

private lemma rev_inf (a b : Mask E) : rev (a ⊓ b) = rev b ⊔ rev a := by
  funext i
  simp only [rev, Pi.inf_apply, Pi.sup_apply]
  cases a i <;> cases b i <;> rfl

private lemma rev_sup (a b : Mask E) : rev (a ⊔ b) = rev b ⊓ rev a := by
  funext i
  simp only [rev, Pi.inf_apply, Pi.sup_apply]
  cases a i <;> cases b i <;> rfl

private lemma exchange_sum (t : PairSpace E) (F : PairSpace E → ℝ) :
    ∑ a : Mask E, F (exchange a t) = ∑ a : Mask E, F (select t a, select t (rev a)) := by
  let e : Mask E → Mask E := fun a i => if t.1 i ≤ t.2 i then !(a i) else a i
  have he : Function.Involutive e := by
    intro a
    funext i
    unfold e
    split <;> simp
  symm
  refine Fintype.sum_equiv (he.toPerm e) _ _ fun a => congrArg F ?_
  change (select t a, select t (rev a)) = exchange (e a) t
  ext i <;> by_cases h : t.1 i ≤ t.2 i
  all_goals
    cases ha : a i <;> simp [select, pick, rev, e, exchange, h, ha, le_of_not_ge]

private def product (P Q f : Space E → ℝ) (t : PairSpace E) :=
  f t.1 * P t.1 * Q t.2

private lemma exchange_le (P Q f : Space E → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (h : ∀ x y, P x * Q y ≤ P (x ⊓ y) * Q (x ⊔ y))
    (hm : Monotone f) (hb : ∃ C, ∀ t, |f t| ≤ C) (t : PairSpace E) :
    ∑ a : Mask E, product P Q f (exchange a t) ≤ ∑ a : Mask E, product Q P f (exchange a t) := by
  obtain ⟨C, hC⟩ := hb
  let A (a : Mask E) := P (select t a) * Q (select t (rev a))
  let B (a : Mask E) := Q (select t a) * P (select t (rev a))
  have hmass : ∑ a, A a = ∑ a, B a := by
    refine Fintype.sum_equiv (rev_twice.toPerm rev) _ _ fun a => ?_
    change A a = B (rev a)
    unfold A B
    rw [rev_twice a, mul_comm]
  have hpair (a b : Mask E) : A a * B b ≤ A (a ⊓ b) * B (a ⊔ b) := by
    have hl := h (select t a) (select t b)
    have hr := h (select t (rev b)) (select t (rev a))
    unfold A B
    rw [rev_inf, rev_sup, select_inf, select_sup, select_inf, select_sup]
    convert! mul_le_mul hl hr (mul_nonneg (hp _) (hq _)) (mul_nonneg (hp _) (hq _)) using 1 <;>
      ring
  have hle := holley A B (fun a => f (select t a) + C)
    (fun a => by change 0 ≤ f (select t a) + C; linarith [(abs_le.mp (hC (select t a))).1])
    (fun _ => mul_nonneg (hp _) (hq _)) (fun _ => mul_nonneg (hq _) (hp _))
    (fun _ _ hab => add_le_add_left (hm (select_mono t hab)) _) hmass hpair
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, add_le_add_iff_right] at hle
  rw [exchange_sum, exchange_sum]
  simpa only [product, A, B, mul_assoc] using hle

private lemma integrate_exchange (F : PairSpace E → ℝ)
    (hi : Integrable F (volume.prod volume)) :
    (∫ t, ∑ a : Mask E, F (exchange a t) ∂volume.prod volume) =
      (Fintype.card (Mask E) : ℝ) * ∫ t, F t ∂volume.prod volume := by
  have hhaar : Measure.IsAddHaarMeasure (volume.prod volume : Measure (PairSpace E)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Space E)) (volume : Measure (Space E))
  have hp (a : Mask E) : MeasurePreserving (exchange a) (volume.prod volume) (volume.prod volume) :=
    Griffiths.preserves _ (exchange_twice a)
  have he (a : Mask E) : MeasurableEmbedding (exchange a) :=
    (show PairSpace E ≃ᵐ PairSpace E from
      ⟨(exchange_twice a).toPerm _, (hp a).measurable, (hp a).measurable⟩).measurableEmbedding
  have hI (a : Mask E) : Integrable (fun t => F (exchange a t)) (volume.prod volume) :=
    (hp a).integrable_comp_of_integrable hi
  rw [integral_finsetSum _ fun a _ => hI a]
  simp_rw [fun a => (hp a).integral_comp (he a) F]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Holley's criterion for two integrable densities on a finite product
of real lines. No positivity assumption on the increasing test is needed. -/
theorem compare (P Q f : Space E → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hP : Integrable P) (hQ : Integrable Q)
    (h : ∀ x y, P x * Q y ≤ P (x ⊓ y) * Q (x ⊔ y)) (hf : Measurable f)
    (hm : Monotone f) (hb : ∃ C, ∀ t, |f t| ≤ C) :
    (∫ t, P t * f t) * (∫ t, Q t) ≤ (∫ t, Q t * f t) * (∫ t, P t) := by
  obtain ⟨C, hC⟩ := hb
  have hbd : ∀ᵐ t ∂volume, ‖f t‖ ≤ C := ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le (hC t)
  have hL : Integrable (product P Q f) (volume.prod volume) :=
    (hP.bdd_mul hf.aestronglyMeasurable hbd).mul_prod hQ
  have hR : Integrable (product Q P f) (volume.prod volume) :=
    (hQ.bdd_mul hf.aestronglyMeasurable hbd).mul_prod hP
  have hd : Integrable (product Q P f - product P Q f) (volume.prod volume) := hR.sub hL
  have hpos : 0 ≤ ∫ t, ∑ a : Mask E, (product Q P f - product P Q f) (exchange a t)
      ∂volume.prod volume := by
    refine integral_nonneg fun t => ?_
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (exchange_le P Q f hp hq h hm ⟨_, hC⟩ t)
  rw [integrate_exchange _ hd, integral_sub' hR hL] at hpos
  have hle := sub_nonneg.mp (nonneg_of_mul_nonneg_right hpos (by positivity))
  unfold product at hle
  rw [integral_prod_mul (fun t => f t * P t) Q, integral_prod_mul (fun t => f t * Q t) P] at hle
  simpa only [mul_comm (f _)] using hle

end
end ConformalQFT.Lattice.SpinOrder
