/-
§15.2：把沿揭示次序的归纳写成全空间上的不等式。

* `fin σ`：停止时已揭示的胞腔；`pre σ c`：揭示 `c` 之前已揭示的胞腔。
* `variational`：**代替 (15.3)**：
  `∫ [Σ_{c 已揭示} h_c + F_{fin}(ω)] W ≤ ∫ [Σ_{c 已揭示} cost_c + F_{fin}(ω')] W`。
* `cond_sum`：逐个胞腔的条件估计可以求和。
* `fresh_sum`：备用噪声 `η_c` 与此前的信息独立。
* `ent_sum`：`E[Σ F(ξ_c)] ≤ E[Σ (h_c + ln E_γ e^F)]`。
-/
import ConformalPhi4.RevealTree

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- 停止时已揭示的胞腔。 -/
def Strat.finA (S : Strat C) (σ : C → Yc) : ℕ → Finset C → Finset C
  | 0, E => E
  | n + 1, E => match S.nxt E σ with
    | none => E
    | some c => S.finA σ n (insert c E)

/-- 揭示 `c` 之前已揭示的胞腔。 -/
def Strat.preA (S : Strat C) (σ : C → Yc) (c : C) : ℕ → Finset C → Finset C
  | 0, E => E
  | n + 1, E => match S.nxt E σ with
    | none => E
    | some d => if c = d then E else S.preA σ c n (insert d E)

/-- 沿揭示次序求和。 -/
noncomputable def Strat.psum (S : Strat C) (ψ : Finset C → (C → Yc) → C → ℝ≥0∞) (σ : C → Yc) (n : ℕ)
    (E : Finset C) : ℝ≥0∞ := ∑ c ∈ S.finA σ n E \ E, ψ (S.preA σ c n E) σ c

section basic

variable {S : Strat C} {σ : C → Yc} {E : Finset C}

lemma finA_some {n : ℕ} {c : C} (h : S.nxt E σ = some c) : S.finA σ (n + 1) E = S.finA σ n (insert c E) := by
  simp [Strat.finA, h]

lemma finA_none {n : ℕ} (h : S.nxt E σ = none) : S.finA σ n E = E := by
  cases n <;> simp [Strat.finA, h]

lemma sub_finA : ∀ (n : ℕ) (E : Finset C), E ⊆ S.finA σ n E
  | 0, _ => Finset.Subset.refl _
  | n + 1, E => by
    rcases h : S.nxt E σ with _ | c
    · rw [finA_none h]
    · rw [finA_some h]; exact (Finset.subset_insert _ _).trans (sub_finA n _)

lemma preA_some_self {n : ℕ} {c : C} (h : S.nxt E σ = some c) : S.preA σ c (n + 1) E = E := by
  simp [Strat.preA, h]

lemma preA_some_ne {n : ℕ} {c d : C} (h : S.nxt E σ = some d) (hcd : c ≠ d) :
    S.preA σ c (n + 1) E = S.preA σ c n (insert d E) := by
  simp [Strat.preA, h, hcd]

lemma psum_none (ψ : Finset C → (C → Yc) → C → ℝ≥0∞) {n : ℕ} (h : n = 0 ∨ S.nxt E σ = none) : S.psum ψ σ n E = 0 := by
  have : S.finA σ n E = E := by
    rcases h with rfl | h
    · rfl
    · exact finA_none h
  rw [Strat.psum, this, Finset.sdiff_self, Finset.sum_empty]

lemma psum_some (ψ : Finset C → (C → Yc) → C → ℝ≥0∞) {n : ℕ} {c : C} (h : S.nxt E σ = some c) :
    S.psum ψ σ (n + 1) E = S.psum ψ σ n (insert c E) + ψ E σ c := by
  have hc := S.nxt_new E σ c h
  have h1 := sub_finA (S := S) (σ := σ) n (insert c E)
  have h2 : S.finA σ (n + 1) E \ E = insert c (S.finA σ n (insert c E) \ insert c E) := by
    rw [finA_some h]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h3, h4⟩
      by_cases hx : x = c
      · exact Or.inl hx
      · exact Or.inr ⟨h3, hx, h4⟩
    · rintro (rfl | ⟨h3, h4, h5⟩)
      · exact ⟨h1 (Finset.mem_insert_self _ _), hc⟩
      · exact ⟨h3, h5⟩
  rw [Strat.psum, h2, Finset.sum_insert (by simp), preA_some_self h, add_comm, Strat.psum]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [preA_some_ne h]
  rintro rfl
  exact (Finset.mem_sdiff.1 hd).2 (Finset.mem_insert_self _ _)

lemma preA_new : ∀ (n : ℕ) (E : Finset C) {c : C}, c ∈ S.finA σ n E → c ∉ E →
    E ⊆ S.preA σ c n E ∧ c ∉ S.preA σ c n E ∧ S.nxt (S.preA σ c n E) σ = some c
  | 0, E, c, h1, h2 => absurd h1 h2
  | n + 1, E, c, h1, h2 => by
    rcases h : S.nxt E σ with _ | d
    · rw [finA_none h] at h1; exact absurd h1 h2
    · by_cases hcd : c = d
      · subst hcd; rw [preA_some_self h]; exact ⟨Finset.Subset.refl _, h2, h⟩
      · rw [preA_some_ne h hcd]
        rw [finA_some h] at h1
        obtain ⟨h3, h4, h5⟩ := preA_new n (insert d E) h1 (by simp [hcd, h2])
        exact ⟨(Finset.subset_insert _ _).trans h3, h4, h5⟩

/-- 步数够时确实停止。 -/
lemma finA_stop : ∀ (n : ℕ) (E : Finset C), Fintype.card C ≤ E.card + n → S.nxt (S.finA σ n E) σ = none
  | 0, E, h => by
    have h1 : E = Finset.univ := (Finset.card_eq_iff_eq_univ E).1 (le_antisymm (Finset.card_le_univ E) (by simpa using h))
    rcases h2 : S.nxt (S.finA σ 0 E) σ with _ | c
    · rfl
    · exact absurd (by rw [Strat.finA, h1]; exact Finset.mem_univ c) (S.nxt_new _ _ _ h2)
  | n + 1, E, h => by
    rcases h1 : S.nxt E σ with _ | c
    · rw [finA_none h1]; exact h1
    · rw [finA_some h1]
      refine finA_stop n _ ?_
      rw [Finset.card_insert_of_notMem (S.nxt_new _ _ _ h1)]; omega

/-- 竞争者的噪声。 -/
lemma run_eq (W : (C → Yc) → ℝ≥0∞) : ∀ (n : ℕ) (E : Finset C) (ω : C → Yc),
    (S.run W σ n E ω).1 = S.finA σ n E ∧ (S.run W σ n E ω).2.2 = S.psum (S.cost W) σ n E ∧
      ∀ c, (S.run W σ n E ω).2.1 c = if c ∈ S.finA σ n E \ E then S.cmp (S.preA σ c n E) σ c else ω c
  | 0, E, ω => ⟨rfl, by rw [psum_none _ (Or.inl rfl)]; rfl, fun c => by simp [Strat.run, Strat.finA]⟩
  | n + 1, E, ω => by
    rcases h : S.nxt E σ with _ | c
    · refine ⟨by rw [finA_none h]; simp [Strat.run, h], ?_, fun d => ?_⟩
      · rw [psum_none _ (Or.inr h)]; simp [Strat.run, h]
      · rw [finA_none h]; simp [Strat.run, h]
    · obtain ⟨h1, h2, h3⟩ := run_eq W n (insert c E) (Function.update ω c (S.cmp E σ c))
      refine ⟨by rw [finA_some h, ← h1]; simp [Strat.run, h], ?_, fun d => ?_⟩
      · rw [psum_some _ h, ← h2]; simp [Strat.run, h]
      · have h4 : (S.run W σ (n + 1) E ω).2.1 d = (S.run W σ n (insert c E) (Function.update ω c (S.cmp E σ c))).2.1 d := by
          simp [Strat.run, h]
        have hc := S.nxt_new E σ c h
        rw [h4, h3 d, finA_some h]
        by_cases hd : d = c
        · subst hd
          have h5 := sub_finA (S := S) (σ := σ) n (insert d E) (Finset.mem_insert_self _ _)
          rw [if_neg (by simp), if_pos (Finset.mem_sdiff.2 ⟨h5, hc⟩), preA_some_self h, Function.update_self]
        · rw [preA_some_ne h hd, Function.update_of_ne hd]
          by_cases h5 : d ∈ S.finA σ n (insert c E) <;> by_cases h6 : d ∈ E <;> simp [h5, h6, hd]

end basic

/-- 逐状态的函数：可测，只依赖已揭示的部分与本胞腔。 -/
structure Loc (ψ : Finset C → (C → Yc) → C → ℝ≥0∞) : Prop where
  meas : ∀ E c, Measurable fun σ => ψ E σ c
  dep : ∀ E c σ τ, (∀ d ∈ insert c E, σ d = τ d) → ψ E σ c = ψ E τ c

section cond

variable {S : Strat C} {W : (C → Yc) → ℝ≥0∞}

lemma psum_meas {ψ : Finset C → (C → Yc) → C → ℝ≥0∞} (hψ : Loc ψ) : ∀ (n : ℕ) (E : Finset C),
    Measurable fun σ => S.psum ψ σ n E
  | 0, E => by simp only [psum_none (S := S) ψ (Or.inl rfl)]; exact measurable_const
  | n + 1, E => by
    have h1 : (fun σ => S.psum ψ σ (n + 1) E) = fun σ => ∑ c : C, if S.nxt E σ = some c then
        S.psum ψ σ n (insert c E) + ψ E σ c else 0 := by
      funext σ
      rcases h : S.nxt E σ with _ | c
      · rw [psum_none _ (Or.inr h)]; simp
      · rw [psum_some _ h]; simp [Option.some.injEq]
    rw [h1]
    exact Finset.measurable_sum _ fun c _ => Measurable.ite (S.nxt_meas E (some c))
      ((psum_meas hψ n _).add (hψ.meas E c)) measurable_const

variable (hW : Wt W)

include hW

/-- **条件估计沿揭示次序求和。** -/
theorem cond_sum {ψ ψ' : Finset C → (C → Yc) → C → ℝ≥0∞} (h : Loc ψ) (h' : Loc ψ')
    (hle : ∀ E σ c, S.nxt E σ = some c →
      ∫⁻ y, ψ E (Function.update σ c y) c * Zm W (insert c E) (Function.update σ c y) ∂γY ≤
        ∫⁻ y, ψ' E (Function.update σ c y) c * Zm W (insert c E) (Function.update σ c y) ∂γY) :
    ∀ (n : ℕ) (E : Finset C) (σ : C → Yc),
      (∫⋯∫⁻_Eᶜ, (fun τ => S.psum ψ τ n E * W τ) ∂fun _ => γY) σ ≤
        (∫⋯∫⁻_Eᶜ, (fun τ => S.psum ψ' τ n E * W τ) ∂fun _ => γY) σ
  | 0, E, σ => by simp only [psum_none (S := S) _ (Or.inl rfl)]; exact le_rfl
  | n + 1, E, σ => by
    rcases h1 : S.nxt E σ with _ | c
    · rw [lm_const hW (k := 0) fun τ hτ => by
        rw [psum_none _ (Or.inr (by rw [← S.nxt_dep E σ τ hτ]; exact h1))], zero_mul]
      exact bot_le
    · have hc' := S.nxt_new E σ c h1
      have e1 : (Eᶜ : Finset C) = insert c (insert c E)ᶜ := by
        ext x; simp only [Finset.mem_compl, Finset.mem_insert, not_or]
        by_cases hx : x = c
        · simp [hx, hc']
        · simp [hx]
      -- 一步的分解
      have key : ∀ {χ : Finset C → (C → Yc) → C → ℝ≥0∞} (_ : Loc χ),
          (∫⋯∫⁻_Eᶜ, (fun τ => S.psum χ τ (n + 1) E * W τ) ∂fun _ => γY) σ =
            ∫⁻ y, (∫⋯∫⁻_(insert c E)ᶜ, (fun τ => S.psum χ τ n (insert c E) * W τ) ∂fun _ => γY) (Function.update σ c y) ∂γY +
              ∫⁻ y, χ E (Function.update σ c y) c * Zm W (insert c E) (Function.update σ c y) ∂γY := by
        intro χ hχ
        have hm : Measurable fun τ => S.psum χ τ (n + 1) E * W τ := (psum_meas hχ _ _).mul hW.meas
        rw [e1, lmarginal_insert _ hm (by simp), ← lintegral_add_left]
        · refine lintegral_congr fun y => ?_
          set σy := Function.update σ c y with hσy
          have hE : ∀ d ∈ E, σ d = σy d := fun d hd => (Function.update_of_ne (fun h : d = c => hc' (h ▸ hd)) _ _).symm
          rw [← lm_const hW (E := insert c E) (σ := σy) (f := fun τ => χ E σy c * W τ) fun _ _ => rfl]
          unfold lmarginal
          rw [← lintegral_add_left]
          · refine lintegral_congr fun z => ?_
            set τ := Function.updateFinset σy (insert c E)ᶜ z with hτ
            have hτE : ∀ d ∈ insert c E, σy d = τ d := fun d hd => by
              have h5 : d ∉ (insert c E)ᶜ := by rw [Finset.mem_compl, not_not]; exact hd
              rw [hτ, Function.updateFinset, dif_neg h5]
            have h2 : S.nxt E τ = some c := by
              rw [← S.nxt_dep E σ τ fun d hd => (hE d hd).trans (hτE d (Finset.mem_insert_of_mem hd))]; exact h1
            show S.psum χ τ (n + 1) E * W τ = S.psum χ τ n (insert c E) * W τ + χ E σy c * W τ
            rw [psum_some _ h2, add_mul, hχ.dep E c σy τ hτE]
          · exact ((psum_meas hχ _ _).mul hW.meas).comp measurable_updateFinset
        · exact (((psum_meas hχ _ _).mul hW.meas).lmarginal _).comp (measurable_update σ)
      rw [key h, key h']
      exact add_le_add (lintegral_mono fun y => cond_sum h h' hle n _ _) (hle E σ c h1)

/-! ### 原来的过程 -/

/-- 条件相对熵作为逐状态的函数。 -/
lemma hc_loc : Loc (fun E σ c => ENNReal.ofReal (hc W E σ c)) :=
  ⟨fun E c => (hc_meas hW E c).ennreal_ofReal, fun E c σ τ h => by
    rw [hc_dep hW fun d hd => h d (Finset.mem_insert_of_mem hd)]⟩

lemma hc_nonneg {E : Finset C} {c : C} (hc' : c ∉ E) (σ : C → Yc) : 0 ≤ hc W E σ c :=
  ent_nonneg (fr_pos hW E σ c) (Integrable.of_bound (fr_meas hW E σ c).aestronglyMeasurable _ (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (fr_pos hW E σ c x)]; exact fr_le hW E σ c x)) (fr_int hW hc' σ)
    (flog_int (fr_meas hW E σ c) (fr_pos hW E σ c) (fr_le hW E σ c))

/-- 一个胞腔的链式法则：`Z_E F_E = ∫ Z_{E ∪ c} F_{E ∪ c} + Z_E h_c`。 -/
lemma cell_eq {E : Finset C} {c : C} (hc' : c ∉ E) (σ : C → Yc) :
    ∫⁻ y, Zm W (insert c E) (Function.update σ c y) * ENNReal.ofReal (Fr W (insert c E) (Function.update σ c y)) ∂γY +
      Zm W E σ * ENNReal.ofReal (hc W E σ c) = Zm W E σ * ENNReal.ofReal (Fr W E σ) := by
  have hZt : Zm W E σ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Zm_le hW E σ)
  have hZp := Zr_pos hW E σ
  set f := fr W E σ c with hf
  set U : Xc → ℝ := fun x => Fr W (insert c E) (Function.update σ c (x, 0)) with hU
  have hfm := fr_meas hW E σ c
  have hf0 := fr_pos hW E σ c
  have hfl := flog_int (γ := stdγ ℕ) hfm hf0 (fr_le hW E σ c)
  have hfi : Integrable f (stdγ ℕ) := Integrable.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (hf0 x)]; exact fr_le hW E σ c x)
  have hUm : Measurable U := (Fr_meas hW _).comp ((measurable_update σ).comp (measurable_id.prodMk measurable_const))
  have h1 : ∀ x, f x * U x = f x * Fr W E σ - f x * Real.log (f x) := fun x => by
    have : Real.log (f x) = -U x + Fr W E σ := by
      simp only [hf, hU, fr, Fr]
      rw [Real.log_div (Zr_pos hW _ _).ne' hZp.ne']; ring
    rw [this]; ring
  have hI : Integrable (fun x => f x * U x) (stdγ ℕ) := by
    simp only [h1]; exact (hfi.mul_const _).sub hfl
  have h2 : ∫ x, f x * U x ∂(stdγ ℕ) = Fr W E σ - hc W E σ c := by
    simp only [h1]
    have e := integral_sub (hfi.mul_const (Fr W E σ)) hfl
    rw [integral_mul_const, fr_int hW hc' σ, one_mul] at e
    exact e
  have e1 : ∫⁻ y, Zm W (insert c E) (Function.update σ c y) * ENNReal.ofReal (Fr W (insert c E) (Function.update σ c y)) ∂γY =
      Zm W E σ * ENNReal.ofReal (Fr W E σ - hc W E σ c) := by
    have h3 : ∀ y : Yc, Zm W (insert c E) (Function.update σ c y) * ENNReal.ofReal (Fr W (insert c E) (Function.update σ c y)) =
        Zm W E σ * ENNReal.ofReal (f y.1 * U y.1) := fun y => by
      have e3 : Zm W (insert c E) (Function.update σ c y) = Zm W (insert c E) (Function.update σ c (y.1, 0)) :=
        Zm_fst hW fun d _ => by by_cases hd : d = c <;> [subst hd; skip] <;> simp [*]
      rw [Fr, e3, ENNReal.ofReal_mul (hf0 _).le, ← mul_assoc]
      congr 1
      rw [fr, ENNReal.ofReal_div_of_pos hZp, ENNReal.ofReal_toReal hZt, ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top ENNReal.one_ne_top (Zm_le hW _ _)), ENNReal.mul_div_cancel (Zm_pos hW E σ).ne' hZt]
    simp only [h3]
    have hm : Measurable fun x : Xc => ENNReal.ofReal (f x * U x) := (hfm.mul hUm).ennreal_ofReal
    have e4 := (measurePreserving_fst (μ := stdγ ℕ) (ν := stdγ ℕ)).lintegral_comp hm
    rw [lintegral_const_mul (f := fun y : Yc => ENNReal.ofReal (f y.1 * U y.1)) _ (hm.comp measurable_fst), e4, ← h2,
      ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => mul_nonneg (hf0 x).le (Fr_nonneg hW _ _))]
  have h4 : 0 ≤ Fr W E σ - hc W E σ c := by
    rw [← h2]; exact integral_nonneg fun x => mul_nonneg (hf0 x).le (Fr_nonneg hW _ _)
  rw [e1, ← mul_add, ← ENNReal.ofReal_add h4 (hc_nonneg hW hc' σ), sub_add_cancel]

/-- 终点的 `F`。 -/
noncomputable def _root_.ConformalPhi4.Reveal.Strat.Ff (S : Strat C) (W : (C → Yc) → ℝ≥0∞) (n : ℕ) (E : Finset C)
    (σ : C → Yc) : ℝ≥0∞ := ENNReal.ofReal (Fr W (S.finA σ n E) σ)

omit hW in
lemma finA_meas : ∀ (n : ℕ) (E A : Finset C), MeasurableSet {σ | S.finA σ n E = A}
  | 0, E, A => by simp only [Strat.finA]; exact MeasurableSet.const _
  | n + 1, E, A => by
    have : {σ | S.finA σ (n + 1) E = A} = ({σ | S.nxt E σ = none} ∩ {_σ | E = A}) ∪
        ⋃ c : C, {σ | S.nxt E σ = some c} ∩ {σ | S.finA σ n (insert c E) = A} := by
      ext σ
      rcases h : S.nxt E σ with _ | c
      · simp [Strat.finA, h]
      · simp [Strat.finA, h]
    rw [this]
    exact ((S.nxt_meas E none).inter (MeasurableSet.const _)).union
      (MeasurableSet.iUnion fun c => (S.nxt_meas E (some c)).inter (finA_meas n _ A))

lemma Ff_meas (n : ℕ) (E : Finset C) : Measurable (S.Ff W n E) := by
  have : S.Ff W n E = fun σ => ∑ A : Finset C, if S.finA σ n E = A then ENNReal.ofReal (Fr W A σ) else 0 := by
    funext σ; simp [Strat.Ff]
  rw [this]
  exact Finset.measurable_sum _ fun A _ => Measurable.ite (finA_meas n E A) (Fr_meas hW A).ennreal_ofReal measurable_const

/-- **原来的过程：熵的链式法则。** -/
theorem main_eq : ∀ (n : ℕ) (E : Finset C) (σ : C → Yc),
    (∫⋯∫⁻_Eᶜ, (fun τ => (S.psum (fun E σ c => ENNReal.ofReal (hc W E σ c)) τ n E + S.Ff W n E τ) * W τ) ∂fun _ => γY) σ =
      Zm W E σ * ENNReal.ofReal (Fr W E σ)
  | 0, E, σ => by
    rw [lm_const hW (k := ENNReal.ofReal (Fr W E σ)) fun τ hτ => by
      rw [psum_none _ (Or.inl rfl), zero_add]
      simp only [Strat.Ff, Strat.finA]
      rw [Fr, Fr, Zm_dep hW hτ], mul_comm]
  | n + 1, E, σ => by
    rcases h1 : S.nxt E σ with _ | c
    · rw [lm_const hW (k := ENNReal.ofReal (Fr W E σ)) fun τ hτ => by
        have h2 : S.nxt E τ = none := by rw [← S.nxt_dep E σ τ hτ]; exact h1
        rw [psum_none _ (Or.inr h2), zero_add]
        simp only [Strat.Ff, finA_none h2]
        rw [Fr, Fr, Zm_dep hW hτ], mul_comm]
    · have hc' := S.nxt_new E σ c h1
      have e1 : (Eᶜ : Finset C) = insert c (insert c E)ᶜ := by
        ext x; simp only [Finset.mem_compl, Finset.mem_insert, not_or]
        by_cases hx : x = c
        · simp [hx, hc']
        · simp [hx]
      have hTm : ∀ n E, Measurable fun τ => (S.psum (fun E σ c => ENNReal.ofReal (hc W E σ c)) τ n E + S.Ff W n E τ) * W τ :=
        fun n E => ((psum_meas (hc_loc hW) _ _).add (Ff_meas hW n E)).mul hW.meas
      have hZm : Measurable fun y => Zm W (insert c E) (Function.update σ c y) := (Zm_meas hW _).comp (measurable_update σ)
      rw [e1, lmarginal_insert _ (hTm _ _) (by simp), ← cell_eq hW hc' σ, Zm_step hW hc', ← lintegral_mul_const _ hZm,
        ← lintegral_add_right _ (hZm.mul_const _)]
      refine lintegral_congr fun y => ?_
      set σy := Function.update σ c y with hσy
      have hE : ∀ d ∈ E, σ d = σy d := fun d hd => (Function.update_of_ne (fun h : d = c => hc' (h ▸ hd)) _ _).symm
      show _ = Zm W (insert c E) σy * _ + Zm W (insert c E) σy * _
      rw [← main_eq n (insert c E) σy, mul_comm (Zm W (insert c E) σy),
        ← lm_const hW (E := insert c E) (σ := σy) (f := fun τ => ENNReal.ofReal (hc W E σ c) * W τ) fun _ _ => rfl]
      unfold lmarginal
      rw [← lintegral_add_left]
      · refine lintegral_congr fun z => ?_
        set τ := Function.updateFinset σy (insert c E)ᶜ z with hτ
        have hτE : ∀ d ∈ insert c E, σy d = τ d := fun d hd => by
          have h5 : d ∉ (insert c E)ᶜ := by rw [Finset.mem_compl, not_not]; exact hd
          rw [hτ, Function.updateFinset, dif_neg h5]
        have hτ' : ∀ d ∈ E, σ d = τ d := fun d hd => (hE d hd).trans (hτE d (Finset.mem_insert_of_mem hd))
        have h2 : S.nxt E τ = some c := by rw [← S.nxt_dep E σ τ hτ']; exact h1
        show (S.psum _ τ (n + 1) E + S.Ff W (n + 1) E τ) * W τ = (S.psum _ τ n (insert c E) + S.Ff W n (insert c E) τ) * W τ +
          ENNReal.ofReal (hc W E σ c) * W τ
        rw [psum_some _ h2, hc_dep hW hτ']
        simp only [Strat.Ff, finA_some h2]
        ring
      · exact (hTm _ _).comp measurable_updateFinset

/-- 竞争者的噪声，在全空间上。 -/
noncomputable def _root_.ConformalPhi4.Reveal.Strat.om' (S : Strat C) (σ : C → Yc) (c : C) : Yc :=
  if c ∈ S.finA σ (Fintype.card C) ∅ then S.cmp (S.preA σ c (Fintype.card C) ∅) σ c else 0

omit hW in
lemma Zm_mono {V : (C → Yc) → ℝ≥0∞} (h : ∀ σ, W σ ≤ V σ) (E : Finset C) (σ : C → Yc) : Zm W E σ ≤ Zm V E σ :=
  lmarginal_mono h σ

lemma Fr_anti {V : (C → Yc) → ℝ≥0∞} (hV : Wt V) (h : ∀ σ, W σ ≤ V σ) (E : Finset C) (σ : C → Yc) : Fr V E σ ≤ Fr W E σ :=
  neg_le_neg (Real.log_le_log (Zr_pos hW E σ) (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Zm_le hV E σ)) (Zm_mono h E σ)))

/-- **带亏量的变分不等式**：`W ≤ V` 是另一个权，`Q = W dμ/Z_W`，`δ = ln(Z_V/Z_W)`。自由能总用 `V` 的。 -/
theorem variationalQ {V : (C → Yc) → ℝ≥0∞} (hV : Wt V) (hle : ∀ σ, W σ ≤ V σ) :
    ∫⁻ σ, (S.psum (fun E σ c => ENNReal.ofReal (hc W E σ c)) σ (Fintype.card C) ∅ +
        ENNReal.ofReal (Fr V (S.finA σ (Fintype.card C) ∅) σ)) * W σ ∂(Measure.pi fun _ => γY) ≤
      ∫⁻ σ, (S.psum (S.cost W) σ (Fintype.card C) ∅ +
        ENNReal.ofReal (Fr V (S.finA σ (Fintype.card C) ∅) (S.om' σ))) * W σ ∂(Measure.pi fun _ => γY) +
      Zm W ∅ 0 * ENNReal.ofReal (Fr W ∅ 0 - Fr V ∅ 0) := by
  have h1 := main_eq (S := S) hW (Fintype.card C) ∅ 0
  have h2 := main_le (S := S) hW hV (Fintype.card C) ∅ 0 0
  have h3 : Zm W ∅ 0 * ENNReal.ofReal (Fr W ∅ (0 : C → Yc)) = Zm W ∅ 0 * ENNReal.ofReal (Fr V ∅ (0 : C → Yc)) +
      Zm W ∅ 0 * ENNReal.ofReal (Fr W ∅ 0 - Fr V ∅ 0) := by
    rw [← mul_add, ← ENNReal.ofReal_add (Fr_nonneg hV _ _) (sub_nonneg.2 (Fr_anti hW hV hle _ _)), add_sub_cancel]
  rw [Finset.compl_empty] at h1 h2
  rw [lintegral_eq_lmarginal_univ (μ := fun _ => γY) (0 : C → Yc), lintegral_eq_lmarginal_univ (μ := fun _ => γY) (0 : C → Yc)]
  refine le_trans (lmarginal_mono (fun σ => ?_) 0) ((le_of_eq (h1.trans h3)).trans (add_le_add (h2.trans (le_of_eq ?_)) le_rfl))
  · exact mul_le_mul_left (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (Fr_anti hW hV hle _ _))) _
  congr 1; congr 1; funext σ
  obtain ⟨e1, e2, e3⟩ := run_eq (S := S) (σ := σ) W (Fintype.card C) ∅ 0
  rw [Strat.val, e2, e1]
  congr 3
  rw [Fr, Fr]
  congr 3
  refine Zm_dep hV fun c hc' => ?_
  rw [e3 c, Strat.om', if_pos hc', if_pos (Finset.mem_sdiff.2 ⟨hc', Finset.notMem_empty _⟩)]

/-- **代替 (15.3) 的变分不等式。** -/
theorem variational :
    ∫⁻ σ, (S.psum (fun E σ c => ENNReal.ofReal (hc W E σ c)) σ (Fintype.card C) ∅ +
        ENNReal.ofReal (Fr W (S.finA σ (Fintype.card C) ∅) σ)) * W σ ∂(Measure.pi fun _ => γY) ≤
      ∫⁻ σ, (S.psum (S.cost W) σ (Fintype.card C) ∅ +
        ENNReal.ofReal (Fr W (S.finA σ (Fintype.card C) ∅) (S.om' σ))) * W σ ∂(Measure.pi fun _ => γY) := by
  have h1 := main_eq (S := S) hW (Fintype.card C) ∅ 0
  have h2 := main_le (S := S) hW hW (Fintype.card C) ∅ 0 0
  rw [← h1, Finset.compl_empty] at h2
  rw [lintegral_eq_lmarginal_univ (μ := fun _ => γY) (0 : C → Yc), lintegral_eq_lmarginal_univ (μ := fun _ => γY) (0 : C → Yc)]
  refine h2.trans (le_of_eq ?_)
  congr 1; congr 1; funext σ
  obtain ⟨e1, e2, e3⟩ := run_eq (S := S) (σ := σ) W (Fintype.card C) ∅ 0
  rw [Strat.val, e2, e1]
  congr 3
  rw [Fr, Fr]
  congr 3
  refine Zm_dep hW fun c hc' => ?_
  rw [e3 c, Strat.om', if_pos hc', if_pos (Finset.mem_sdiff.2 ⟨hc', Finset.notMem_empty _⟩)]

/-- 全空间上的求和不等式。 -/
theorem cond_sum' {ψ ψ' : Finset C → (C → Yc) → C → ℝ≥0∞} (h : Loc ψ) (h' : Loc ψ')
    (hle : ∀ E σ c, S.nxt E σ = some c →
      ∫⁻ y, ψ E (Function.update σ c y) c * Zm W (insert c E) (Function.update σ c y) ∂γY ≤
        ∫⁻ y, ψ' E (Function.update σ c y) c * Zm W (insert c E) (Function.update σ c y) ∂γY) :
    ∫⁻ σ, S.psum ψ σ (Fintype.card C) ∅ * W σ ∂(Measure.pi fun _ => γY) ≤
      ∫⁻ σ, S.psum ψ' σ (Fintype.card C) ∅ * W σ ∂(Measure.pi fun _ => γY) := by
  have := cond_sum hW h h' hle (Fintype.card C) ∅ 0
  rw [Finset.compl_empty] at this
  rwa [lintegral_eq_lmarginal_univ (μ := fun _ => γY) (0 : C → Yc), lintegral_eq_lmarginal_univ (μ := fun _ => γY) (0 : C → Yc)]

/-- 备用噪声与此前的信息、与 `ξ_c` 都独立。 -/
theorem fresh_sum {q : C → Xc → ℝ≥0∞} (hq : ∀ c, Measurable (q c)) :
    ∫⁻ σ, S.psum (fun _ σ c => q c (σ c).2) σ (Fintype.card C) ∅ * W σ ∂(Measure.pi fun _ => γY) ≤
      ∫⁻ σ, S.psum (fun _ _ c => ∫⁻ x, q c x ∂(stdγ ℕ)) σ (Fintype.card C) ∅ * W σ ∂(Measure.pi fun _ => γY) := by
  refine cond_sum' hW ⟨fun _ c => (hq c).comp ((measurable_pi_apply c).snd), fun _ c σ τ h => by
    rw [h c (Finset.mem_insert_self _ _)]⟩ ⟨fun _ _ => measurable_const, fun _ _ _ _ _ => rfl⟩ fun E σ c h1 => le_of_eq ?_
  have hc' := S.nxt_new E σ c h1
  have e3 : ∀ y : Yc, Zm W (insert c E) (Function.update σ c y) = Zm W (insert c E) (Function.update σ c (y.1, 0)) := fun y =>
    Zm_fst hW fun d _ => by by_cases hd : d = c <;> [subst hd; skip] <;> simp [*]
  have hm : Measurable fun x : Xc => Zm W (insert c E) (Function.update σ c (x, 0)) :=
    (Zm_meas hW _).comp ((measurable_update σ).comp (measurable_id.prodMk measurable_const))
  simp only [Function.update_self, e3]
  have k1 : Measurable fun y : Yc => q c y.2 * Zm W (insert c E) (Function.update σ c (y.1, 0)) :=
    ((hq c).comp measurable_snd).mul (hm.comp measurable_fst)
  have k2 : Measurable fun y : Yc => (∫⁻ x, q c x ∂(stdγ ℕ)) * Zm W (insert c E) (Function.update σ c (y.1, 0)) :=
    (hm.comp measurable_fst).const_mul _
  show ∫⁻ y : Yc, q c y.2 * Zm W (insert c E) (Function.update σ c (y.1, 0)) ∂γY =
    ∫⁻ y : Yc, (∫⁻ x, q c x ∂(stdγ ℕ)) * Zm W (insert c E) (Function.update σ c (y.1, 0)) ∂γY
  rw [lintegral_prod _ k1.aemeasurable, lintegral_prod _ k2.aemeasurable]
  refine lintegral_congr fun x => ?_
  show ∫⁻ y, q c y * Zm W (insert c E) (Function.update σ c (x, 0)) ∂(stdγ ℕ) =
    ∫⁻ _y : Xc, (∫⁻ x, q c x ∂(stdγ ℕ)) * Zm W (insert c E) (Function.update σ c (x, 0)) ∂(stdγ ℕ)
  rw [lintegral_mul_const _ (hq c), lintegral_const, measure_univ, mul_one]

/-- 胞腔中的量由条件相对熵与指数矩控制。 -/
theorem ent_sum {F : C → Xc → ℝ} (hF : ∀ c, Measurable (F c)) (hF0 : ∀ c x, 0 ≤ F c x) {m : C → ℝ} (hm0 : ∀ c, 0 ≤ m c)
    (he : ∀ c, Integrable (fun x => Real.exp (F c x)) (stdγ ℕ)) (hm : ∀ c, Real.log (∫ x, Real.exp (F c x) ∂(stdγ ℕ)) ≤ m c) :
    ∫⁻ σ, S.psum (fun _ σ c => ENNReal.ofReal (F c (σ c).1)) σ (Fintype.card C) ∅ * W σ ∂(Measure.pi fun _ => γY) ≤
      ∫⁻ σ, S.psum (fun E σ c => ENNReal.ofReal (hc W E σ c + m c)) σ (Fintype.card C) ∅ * W σ ∂(Measure.pi fun _ => γY) := by
  refine cond_sum' hW ⟨fun _ c => ((hF c).comp ((measurable_pi_apply c).fst)).ennreal_ofReal, fun _ c σ τ h => by
    rw [h c (Finset.mem_insert_self _ _)]⟩ ⟨fun E c => ((hc_meas hW E c).add_const _).ennreal_ofReal, fun E c σ τ h => by
    rw [hc_dep hW fun d hd => h d (Finset.mem_insert_of_mem hd)]⟩ fun E σ c h1 => ?_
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

end cond

end Reveal

end ConformalPhi4
