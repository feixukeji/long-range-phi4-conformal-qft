import ConformalQFT.LatticeDefinitions
import ConformalPhi4.FieldBorel
import ConformalQFT.SpinFieldBound

/-! Measurable embedding of tempered lattice spins into the weak dual of Schwartz space. -/

open MeasureTheory ConformalPhi4 Set
namespace ConformalQFT.Lattice

namespace SpinField
open SchwartzSep
noncomputable section

lemma admissible_measurable : MeasurableSet {σ | Admissible σ} := by
  have he : {σ | Admissible σ} = ⋃ k : ℕ, ⋂ n : ℕ,
      {σ : Spin | (∑ z ∈ ball (n+1), (σ z)^2) ≤ (k:ℝ) * (ball (n+1)).card} := by
    ext σ
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, Admissible]
    constructor
    · rintro ⟨C,hC⟩
      obtain ⟨k,hk⟩ := exists_nat_ge C
      exact ⟨k, fun n => (hC (n+1) (by omega)).trans
        (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))⟩
    · rintro ⟨k,hk⟩
      refine ⟨k, fun n hn => ?_⟩
      cases n with
      | zero => omega
      | succ n => exact hk n
  rw [he]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    measurableSet_le ?_ measurable_const
  exact Finset.measurable_sum _ fun z _ => (measurable_pi_apply z).pow_const 2

private lemma bound_nonneg (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (σ : Spin) :
    0 ≤ (∑' z, weight σ z) * factor Δ Λ :=
  mul_nonneg (tsum_nonneg fun z => by unfold weight; positivity) (by unfold factor; positivity)

private def distribution (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) {σ : Spin} (hσ : Admissible σ) :
    Config := by
  change Test →L[ℝ] ℝ
  refine SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℝ)
    (fun f => ∑' z, term Δ Λ σ f z) ?_ ?_ ?_
  · intro f g
    rw [← (summable_bound Δ hΛ hσ f).1.tsum_add (summable_bound Δ hΛ hσ g).1]
    exact tsum_congr fun z => by simp only [term, add_apply, mul_add]
  · intro c f
    rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun z => by simp only [term, smul_apply, smul_eq_mul]; ring
  · exact ⟨Finset.range (5+1) ×ˢ Finset.range (5+1), _, bound_nonneg Δ hΛ σ,
      fun f => (summable_bound Δ hΛ hσ f).2⟩

/-- On the complement of the measurable domain of positive scales and
square-bounded configurations the field is set to zero. -/
def value (Δ Λ : ℝ) (σ : Spin) : Config := by
  classical
  exact if h : 0 < Λ ∧ Admissible σ then distribution Δ h.1 h.2 else 0

theorem hasSum (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) {σ : Spin} (hσ : Admissible σ) (f : Test) :
    HasSum (fun z => Λ^(Δ-3) * σ z * f (Λ⁻¹ • embed z)) (value Δ Λ σ f) := by
  rw [value, dif_pos (And.intro hΛ hσ)]
  exact (summable_bound Δ hΛ hσ f).1.hasSum

/-- Pointwise control by a fixed seminorm, with a measurable sample-dependent factor. -/
theorem bound (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (σ : Spin) (f : Test) :
    |value Δ Λ σ f| ≤ ((∑' z, weight σ z) * factor Δ Λ) * P R3 5 f := by
  by_cases hσ : Admissible σ
  · rw [← (hasSum Δ hΛ hσ f).tsum_eq]
    exact (summable_bound Δ hΛ hσ f).2
  rw [value, dif_neg (show ¬(0 < Λ ∧ Admissible σ) from fun h => hσ h.2)]
  change |(0:ℝ)| ≤ _
  rw [abs_zero]
  exact mul_nonneg (bound_nonneg Δ hΛ σ) (apply_nonneg _ _)

lemma weight_sum_measurable : Measurable (fun σ => ∑' z, weight σ z) :=
  Measurable.tsum fun z => (measurable_pi_apply z).abs.div_const _

theorem mem_KK (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (σ : Spin) {N : ℕ}
    (hN : (∑' z, weight σ z) * factor Δ Λ ≤ N) :
    value Δ Λ σ ∈ FieldBorel.KK R3 5 N :=
  fun f => (bound Δ hΛ σ f).trans (mul_le_mul_of_nonneg_right hN (apply_nonneg _ _))

/-- Joint measurability in the positive scale and all spin coordinates, with
the same zero extension to the full product. -/
theorem measurable_uncurry (Δ : ℝ) : Measurable (Function.uncurry (value Δ)) := by
  let A : Set (ℝ × Spin) := {p | 0 < p.1 ∧ Admissible p.2}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (admissible_measurable.preimage measurable_snd)
  have hm (f : Test) : Measurable (fun p : ℝ × Spin => value Δ p.1 p.2 f) := by
    have he : (fun p : ℝ × Spin => value Δ p.1 p.2 f) =
        A.indicator (fun p => ∑' z, term Δ p.1 p.2 f z) := by
      funext p
      by_cases hp : p ∈ A
      · rw [indicator_of_mem hp]
        exact (hasSum Δ hp.1 hp.2 f).tsum_eq.symm
      rw [indicator_of_notMem hp, value, dif_neg (show ¬(0 < p.1 ∧ Admissible p.2) from hp)]
      rfl
    rw [he]
    refine Measurable.indicator (Measurable.tsum fun z => ?_) hA
    have heval : Measurable (fun p : ℝ × Spin => f (p.1⁻¹ • embed z)) :=
      f.continuous.measurable.comp (measurable_fst.inv.smul (measurable_const (a := embed z)))
    have hpow : Measurable (fun p : ℝ × Spin => p.1 ^ (Δ-3)) := measurable_fst.pow_const _
    have hspin : Measurable (fun p : ℝ × Spin => p.2 z) :=
      (show Measurable (fun σ : Spin => σ z) from measurable_pi_apply z).comp measurable_snd
    exact (hpow.mul hspin).mul heval
  have h : @Measurable (ℝ × Spin) Config _ (FieldBorel.cyl R3) (Function.uncurry (value Δ)) :=
    measurable_comap_iff.mpr (measurable_pi_lambda _ hm)
  intro U hU
  have hu : MeasurableSet[FieldBorel.cyl R3] U := FieldBorel.borel_eq (E := R3) ▸ hU
  exact h hu

theorem measurable (Δ Λ : ℝ) : Measurable (value Δ Λ) :=
  (measurable_uncurry Δ).comp (measurable_const.prodMk measurable_id)

end
end SpinField

theorem spin_field (Δ : ℝ) :
    ∃ X : ℝ → Spin → Config, ∀ Λ > 0, Measurable (X Λ) ∧
      (∀ σ : Spin, (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (∑ z ∈ ball n, (σ z)^2) ≤ C * (ball n).card) →
        ∀ f : Test, HasSum (fun z => Λ^(Δ-3)*σ z * f (Λ⁻¹ • embed z)) (X Λ σ f)) ∧
      (∀ f : Test, HasCompactSupport f → ∀ σ : Spin,
        (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (∑ z ∈ ball n, (σ z)^2) ≤ C * (ball n).card) →
        ∀ E : Finset Site, (∀ z, f (Λ⁻¹ • embed z) ≠ 0 → z ∈ E) →
          X Λ σ f = ∑ z ∈ E, Λ^(Δ-3)*σ z * f (Λ⁻¹ • embed z)) := by
  refine ⟨SpinField.value Δ, fun Λ hΛ => ⟨SpinField.measurable Δ Λ,
    fun σ hσ f => SpinField.hasSum Δ hΛ hσ f, ?_⟩⟩
  intro f _ σ hσ E hE
  refine (SpinField.hasSum Δ hΛ hσ f).unique (hasSum_sum_of_ne_finset_zero fun z hz => ?_)
  rw [show f (Λ⁻¹ • embed z) = 0 from by_contra fun h => hz (hE z h), mul_zero]

theorem spin_embedding {Δ : ℝ} {π : State} (h : Tempered π) :
    ∃ X : ℝ → Spin → Config, ∀ Λ > 0, Measurable (X Λ) ∧ ∀ᵐ σ ∂π, ∀ f : Test,
      HasSum (fun z => Λ^(Δ-3)*σ z * f (Λ⁻¹ • embed z)) (X Λ σ f) :=
  ⟨SpinField.value Δ, fun Λ hΛ => ⟨SpinField.measurable Δ Λ,
    h.2.mono fun _ hσ f => SpinField.hasSum Δ hΛ hσ f⟩⟩

end ConformalQFT.Lattice
