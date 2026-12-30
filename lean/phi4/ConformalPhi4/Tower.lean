/-
揭示完以后对未揭示的胞腔先积分：`E[G(𝔈, σ)] = E[E[G(𝔈, σ) | 𝔈 与 𝔈 中的噪声]]`。
-/
import ConformalPhi4.RevealSum

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

variable {C : Type*} [Fintype C] [DecidableEq C] {S : Strat C}

/-- 终集只依赖它自己的胞腔中的噪声。 -/
lemma finA_stab {σ τ : C → Yc} : ∀ (n : ℕ) (E : Finset C), (∀ c ∈ S.finA σ n E, σ c = τ c) → S.finA τ n E = S.finA σ n E
  | 0, _, _ => rfl
  | n + 1, E, h => by
    have h1 : S.nxt E σ = S.nxt E τ := S.nxt_dep E σ τ fun c hc => h c (sub_finA _ _ hc)
    rcases h2 : S.nxt E σ with _ | c
    · rw [finA_none h2, finA_none (h1 ▸ h2)]
    · rw [finA_some h2] at h ⊢
      rw [finA_some (h1 ▸ h2)]
      exact finA_stab n _ h

/-- **塔性质。** -/
theorem tower {G : Finset C → (C → Yc) → ℝ≥0∞} (hG : ∀ A, Measurable (G A)) (n : ℕ) (E : Finset C) :
    ∫⁻ σ, G (S.finA σ n E) σ ∂(Measure.pi fun _ => γY) = ∫⁻ σ, (∫⋯∫⁻_(S.finA σ n E)ᶜ, G (S.finA σ n E) ∂fun _ => γY) σ ∂(Measure.pi fun _ => γY) := by
  have key : ∀ {H : Finset C → (C → Yc) → ℝ≥0∞}, (∀ A, Measurable (H A)) → ∫⁻ σ, H (S.finA σ n E) σ ∂(Measure.pi fun _ => γY) =
      ∑ A : Finset C, ∫⁻ σ, {σ | S.finA σ n E = A}.indicator (H A) σ ∂(Measure.pi fun _ => γY) := fun {H} hH => by
    rw [← lintegral_finsetSum (f := fun A => {σ | S.finA σ n E = A}.indicator (H A)) _ fun A _ => (hH A).indicator (finA_meas n E A)]
    refine lintegral_congr fun σ => ?_
    rw [Finset.sum_eq_single (S.finA σ n E)]
    · exact (Set.indicator_of_mem (s := {σ' | S.finA σ' n E = S.finA σ n E}) (show σ ∈ {σ' | S.finA σ' n E = S.finA σ n E} from rfl) (H (S.finA σ n E))).symm
    · intro A _ hA; exact Set.indicator_of_notMem (s := {σ' | S.finA σ' n E = A}) (fun h => hA (Eq.symm h)) (H A)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [key hG, key fun A => (hG A).lmarginal _]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hm : Measurable ({σ | S.finA σ n E = A}.indicator (G A)) := (hG A).indicator (finA_meas n E A)
  rw [lintegral_eq_lmarginal_univ (μ := fun _ => γY) (0 : C → Yc), lintegral_eq_lmarginal_univ (μ := fun _ => γY) (0 : C → Yc),
    show (Finset.univ : Finset C) = A ∪ Aᶜ from (Finset.union_compl A).symm, lmarginal_union _ _ hm (disjoint_compl_right),
    lmarginal_union _ _ (((hG A).lmarginal _).indicator (finA_meas n E A)) (disjoint_compl_right)]
  congr 1
  have e : ∀ {f : (C → Yc) → ℝ≥0∞}, (∫⋯∫⁻_Aᶜ, ({σ : C → Yc | S.finA σ n E = A}.indicator f) ∂fun _ => γY) = {σ | S.finA σ n E = A}.indicator (∫⋯∫⁻_Aᶜ, f ∂fun _ => γY) := fun {f} => by
    funext σ
    have h1 : ∀ y : ∀ _ : (Aᶜ : Finset C), Yc, (Function.updateFinset σ Aᶜ y ∈ {σ | S.finA σ n E = A} ↔ σ ∈ {σ | S.finA σ n E = A}) := fun y => by
      have h2 : ∀ c ∈ A, Function.updateFinset σ Aᶜ y c = σ c := fun c hc => by
        rw [Function.updateFinset, dif_neg (by simpa using hc)]
      constructor
      · intro h; exact (finA_stab (σ := Function.updateFinset σ Aᶜ y) (τ := σ) n E fun c hc => h2 c (h ▸ hc)).trans h
      · intro h; exact (finA_stab (σ := σ) (τ := Function.updateFinset σ Aᶜ y) n E fun c hc => (h2 c (h ▸ hc)).symm).trans h
    by_cases h : σ ∈ {σ | S.finA σ n E = A}
    · rw [Set.indicator_of_mem h, lmarginal, lmarginal]
      exact lintegral_congr fun y => Set.indicator_of_mem ((h1 y).2 h) _
    · rw [Set.indicator_of_notMem h, lmarginal]
      rw [lintegral_congr fun y => Set.indicator_of_notMem (fun h3 => h ((h1 y).1 h3)) f, lintegral_zero]
  rw [e, e]
  have h5 : ∫⋯∫⁻_Aᶜ, (∫⋯∫⁻_Aᶜ, G A ∂fun _ => γY) ∂(fun _ => γY) = ∫⋯∫⁻_Aᶜ, G A ∂fun _ => γY := by
    funext σ
    rw [lmarginal]
    rw [lintegral_congr fun y => lmarginal_congr (μ := fun _ => γY) (s := Aᶜ) (f := G A) (x := Function.updateFinset σ Aᶜ y) (y := σ) fun c hc => by
      rw [Function.updateFinset, dif_neg hc], lintegral_const, measure_univ, mul_one]
  rw [h5]

end Reveal

end ConformalPhi4
