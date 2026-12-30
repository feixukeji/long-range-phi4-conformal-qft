/-
沿揭示次序求和，限制在一部分胞腔上；已揭示的集合的可测性。
-/
import ConformalPhi4.RevealSum
import ConformalPhi4.RevealAlg

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

variable {C : Type*} [Fintype C] [DecidableEq C] {S : Strat C} {W : (C → Yc) → ℝ≥0∞} (hW : Wt W)

include hW

/-- 一个胞腔中的量由条件相对熵与指数矩控制。 -/
theorem ent_step {F : C → Xc → ℝ} (hF : ∀ c, Measurable (F c)) (hF0 : ∀ c x, 0 ≤ F c x) {m : C → ℝ}
    (he : ∀ c, Integrable (fun x => Real.exp (F c x)) (stdγ ℕ)) (hm : ∀ c, Real.log (∫ x, Real.exp (F c x) ∂(stdγ ℕ)) ≤ m c)
    {E : Finset C} {σ : C → Yc} {c : C} (h1 : S.nxt E σ = some c) :
    ∫⁻ y, ENNReal.ofReal (F c (Function.update σ c y c).1) * Zm W (insert c E) (Function.update σ c y) ∂γY ≤
      ∫⁻ y, ENNReal.ofReal (hc W E (Function.update σ c y) c + m c) * Zm W (insert c E) (Function.update σ c y) ∂γY := by
  have hc' := S.nxt_new E σ c h1
  have hZt : Zm W E σ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Zm_le hW E σ)
  have hZp := Zr_pos hW E σ
  set f := fr W E σ c with hf
  have hfm := fr_meas hW E σ c
  have hf0 := fr_pos hW E σ c
  have e3 : ∀ y : Yc, Zm W (insert c E) (Function.update σ c y) = Zm W E σ * ENNReal.ofReal (f y.1) := fun y => by
    have : Zm W (insert c E) (Function.update σ c y) = Zm W (insert c E) (Function.update σ c (y.1, 0)) :=
      Zm_fst hW fun d _ => by by_cases hd : d = c <;> [subst hd; skip] <;> simp [*]
    rw [this, hf, fr, ENNReal.ofReal_div_of_pos hZp, ENNReal.ofReal_toReal hZt, ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top ENNReal.one_ne_top (Zm_le hW _ _)), ENNReal.mul_div_cancel (Zm_pos hW E σ).ne' hZt]
  have hfi : Integrable f (stdγ ℕ) := Integrable.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (hf0 x)]; exact fr_le hW E σ c x)
  have hfl := flog_int (γ := stdγ ℕ) hfm hf0 (fr_le hW E σ c)
  have hent := hc_nonneg hW hc' σ
  -- `F ≤ e^F` 可积
  have hFi : Integrable (F c) (stdγ ℕ) := (he c).mono' (hF c).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 c x)]; linarith [Real.add_one_le_exp (F c x)])
  have hfF : Integrable (fun x => f x * F c x) (stdγ ℕ) :=
    hFi.bdd_mul (c := ((Zm W E σ).toReal)⁻¹) hfm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (hf0 x)]; exact fr_le hW E σ c x)
  have key := ent_bd hf0 hfi (fr_int hW hc' σ) hfF hfl (he c)
  have key2 : ∫ x, f x * F c x ∂(stdγ ℕ) ≤ hc W E σ c + m c := key.trans (add_le_add le_rfl (hm c))
  simp only [Function.update_self, e3]
  have h2 : ∀ y, hc W E (Function.update σ c y) c = hc W E σ c := fun y =>
    hc_dep hW (fun d hd => Function.update_of_ne (fun h : d = c => hc' (h ▸ hd)) _ _) c
  simp only [h2]
  have hm1 : Measurable fun x : Xc => ENNReal.ofReal (F c x) * (Zm W E σ * ENNReal.ofReal (f x)) :=
    (hF c).ennreal_ofReal.mul (hfm.ennreal_ofReal.const_mul _)
  have hm2 : Measurable fun x : Xc => ENNReal.ofReal (hc W E σ c + m c) * (Zm W E σ * ENNReal.ofReal (f x)) :=
    (hfm.ennreal_ofReal.const_mul _).const_mul _
  have mp := measurePreserving_fst (μ := stdγ ℕ) (ν := stdγ ℕ)
  rw [show ∫⁻ y : Yc, ENNReal.ofReal (F c y.1) * (Zm W E σ * ENNReal.ofReal (f y.1)) ∂γY = _ from mp.lintegral_comp hm1,
    show ∫⁻ y : Yc, ENNReal.ofReal (hc W E σ c + m c) * (Zm W E σ * ENNReal.ofReal (f y.1)) ∂γY = _ from mp.lintegral_comp hm2]
  rw [lintegral_const_mul _ (hfm.ennreal_ofReal.const_mul _), lintegral_const_mul _ hfm.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun x => (hf0 x).le), fr_int hW hc' σ, ENNReal.ofReal_one, mul_one]
  have e5 : ∀ x, ENNReal.ofReal (F c x) * (Zm W E σ * ENNReal.ofReal (f x)) = Zm W E σ * ENNReal.ofReal (f x * F c x) := fun x => by
    rw [ENNReal.ofReal_mul (hf0 x).le]; ring
  simp only [e5]
  rw [lintegral_const_mul (f := fun x => ENNReal.ofReal (f x * F c x)) _ (hfm.mul (hF c)).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hfF (ae_of_all _ fun x => mul_nonneg (hf0 x).le (hF0 c x)), mul_comm]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal key2) _


/-- 限制在满足 `p` 的胞腔上。 -/
theorem ent_sum_p (p : C → Prop) [DecidablePred p] {F : C → Xc → ℝ} (hF : ∀ c, Measurable (F c)) (hF0 : ∀ c x, 0 ≤ F c x) {m : C → ℝ}
    (he : ∀ c, Integrable (fun x => Real.exp (F c x)) (stdγ ℕ)) (hm : ∀ c, Real.log (∫ x, Real.exp (F c x) ∂(stdγ ℕ)) ≤ m c) :
    ∫⁻ σ, S.psum (fun _ σ c => if p c then ENNReal.ofReal (F c (σ c).1) else 0) σ (Fintype.card C) ∅ * W σ ∂(Measure.pi fun _ => γY) ≤
      ∫⁻ σ, S.psum (fun E σ c => if p c then ENNReal.ofReal (hc W E σ c + m c) else 0) σ (Fintype.card C) ∅ * W σ ∂(Measure.pi fun _ => γY) := by
  refine cond_sum' hW ⟨fun _ c => ?_, fun _ c σ τ h => by
    rw [h c (Finset.mem_insert_self _ _)]⟩ ⟨fun E c => ?_, fun E c σ τ h => by
    rw [hc_dep hW fun d hd => h d (Finset.mem_insert_of_mem hd)]⟩ fun E σ c h1 => ?_
  · split_ifs
    · exact ((hF c).comp ((measurable_pi_apply c).fst)).ennreal_ofReal
    · exact measurable_const
  · split_ifs
    · exact ((hc_meas hW E c).add_const _).ennreal_ofReal
    · exact measurable_const
  · by_cases h : p c
    · simp only [h, if_true]; exact ent_step hW hF hF0 he hm h1
    · simp only [h, if_false, zero_mul]; exact le_rfl

omit hW in
/-- 分情形的函数的可测性：在 `{已揭示的集合 = E}` 上各自可测。 -/
lemma fin_meas {β : Type*} [MeasurableSpace β] {f : Finset C → (C → Yc) → β} (h : ∀ E, Measurable (f E)) (n : ℕ) (E₀ : Finset C) :
    Measurable fun σ => f (S.finA σ n E₀) σ := by
  intro B hB
  have : (fun σ => f (S.finA σ n E₀) σ) ⁻¹' B = ⋃ E : Finset C, {σ | S.finA σ n E₀ = E} ∩ f E ⁻¹' B := by
    ext σ; simp
  rw [this]
  exact MeasurableSet.iUnion fun E => (finA_meas n E₀ E).inter (h E hB)

end Reveal

end ConformalPhi4
