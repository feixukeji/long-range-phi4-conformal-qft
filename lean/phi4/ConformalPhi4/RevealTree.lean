/-
§15.2：沿揭示次序的归纳。

`C` 是有限个胞腔，每个胞腔的噪声是 `Y = X × X` 的一点 `(ξ, η)`：`ξ` 是原来的噪声，`η` 是一份独立的
高斯噪声，只供竞争者使用。`W ∈ (0, 1]` 是密度 `e^{-U}`，只依赖各个 `ξ`。

* `Strat`：揭示的规则：由已揭示的部分决定下一个胞腔，或停止；竞争者的比例 `a`、`b` 与平移 `g` 也由已揭示的
  部分决定。
* `run`：从状态 `(E, ω')` 出发走到停止：最终揭示的集合、竞争者的噪声、代价之和。
* `Fr E = -ln Z_E`，`Z_E(ω) = ∫ e^{-U} dμ(E 外的噪声)`。
* `main_le`：`Z_E(σ) F_E(ω') ≤ ∫ [代价之和 + F_{最终}(竞争者)] W`。
* `main_eq`：原来的过程取等号，代价是相对熵。
-/
import ConformalPhi4.L2Cell
import Mathlib.MeasureTheory.Integral.Marginal

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

/-- 一个胞腔的噪声坐标。 -/
abbrev Xc := ℕ → ℝ

/-- 原来的噪声与备用的噪声。 -/
abbrev Yc := Xc × Xc

noncomputable abbrev γY : Measure Yc := (stdγ ℕ).prod (stdγ ℕ)

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- 揭示的规则。 -/
structure Strat (C : Type*) [DecidableEq C] where
  nxt : Finset C → (C → Yc) → Option C
  a : C → ℝ
  b : C → ℝ
  g : Finset C → (C → Yc) → C → LS
  nxt_new : ∀ E σ c, nxt E σ = some c → c ∉ E
  nxt_dep : ∀ E σ τ, (∀ c ∈ E, σ c = τ c) → nxt E σ = nxt E τ
  g_dep : ∀ E σ τ, (∀ c ∈ E, σ c = τ c) → g E σ = g E τ
  nxt_meas : ∀ E o, MeasurableSet {σ | nxt E σ = o}
  g_meas : ∀ E c, Measurable fun σ => (g E σ c).c
  gn_meas : ∀ E c, Measurable fun σ => ‖g E σ c‖
  g_zero : ∀ E σ c, ‖g E σ c‖ = 0 → (g E σ c).c = 0
  ab : ∀ c, a c ^ 2 + b c ^ 2 = 1
  b1 : ∀ c, a c = 0 → b c = 1

/-- 权 `W = e^{-U}`：可测，取值于 `(0, 1]`，只依赖原来的噪声。 -/
structure Wt (W : (C → Yc) → ℝ≥0∞) : Prop where
  meas : Measurable W
  pos : ∀ σ, 0 < W σ
  le_one : ∀ σ, W σ ≤ 1
  fst : ∀ σ τ, (∀ c, (σ c).1 = (τ c).1) → W σ = W τ

/-- `Z_E`。 -/
noncomputable def Zm (W : (C → Yc) → ℝ≥0∞) (E : Finset C) : (C → Yc) → ℝ≥0∞ :=
  ∫⋯∫⁻_Eᶜ, W ∂fun _ => γY

/-- `F_E = -ln Z_E`。 -/
noncomputable def Fr (W : (C → Yc) → ℝ≥0∞) (E : Finset C) (σ : C → Yc) : ℝ := -Real.log (Zm W E σ).toReal

/-- 胞腔 `c` 的条件密度 `f(x) = Z_{E ∪ c}(σ, x)/Z_E(σ)`。 -/
noncomputable def fr (W : (C → Yc) → ℝ≥0∞) (E : Finset C) (σ : C → Yc) (c : C) (x : Xc) : ℝ :=
  (Zm W (insert c E) (Function.update σ c (x, 0))).toReal / (Zm W E σ).toReal

/-- 条件相对熵。 -/
noncomputable def hc (W : (C → Yc) → ℝ≥0∞) (E : Finset C) (σ : C → Yc) (c : C) : ℝ := ent (stdγ ℕ) (fr W E σ c)

section Z

variable {W : (C → Yc) → ℝ≥0∞} (hW : Wt W)

include hW

lemma Zm_meas (E : Finset C) : Measurable (Zm W E) := hW.meas.lmarginal _

lemma Zm_le (E : Finset C) (σ : C → Yc) : Zm W E σ ≤ 1 := by
  refine (lmarginal_mono (fun σ => hW.le_one σ) σ).trans (le_of_eq ?_)
  simp [lmarginal]

lemma Zm_dep {E : Finset C} {σ τ : C → Yc} (h : ∀ c ∈ E, σ c = τ c) : Zm W E σ = Zm W E τ :=
  lmarginal_congr _ _ fun i hi => h i (by simpa using hi)

lemma Zm_pos (E : Finset C) (σ : C → Yc) : 0 < Zm W E σ := by
  unfold Zm lmarginal
  have hm : Measurable fun y : ∀ i : (Eᶜ : Finset C), Yc => W (Function.updateFinset σ Eᶜ y) :=
    hW.meas.comp measurable_updateFinset
  rw [lintegral_pos_iff_support hm]
  have : Function.support (fun y : ∀ i : (Eᶜ : Finset C), Yc => W (Function.updateFinset σ Eᶜ y)) = univ :=
    eq_univ_of_forall fun y => (hW.pos _).ne'
  rw [this, measure_univ]; exact one_pos

lemma Zm_step {E : Finset C} {c : C} (hc : c ∉ E) (σ : C → Yc) :
    Zm W E σ = ∫⁻ y, Zm W (insert c E) (Function.update σ c y) ∂γY := by
  have h1 : (Eᶜ : Finset C) = insert c (insert c E)ᶜ := by
    ext x; simp only [Finset.mem_compl, Finset.mem_insert, not_or]
    by_cases hx : x = c
    · simp [hx, hc]
    · simp [hx]
  have h2 : c ∉ (insert c E)ᶜ := by simp
  unfold Zm
  rw [h1, lmarginal_insert _ hW.meas h2]

/-- `Z_E` 只依赖原来的噪声。 -/
lemma Zm_fst {E : Finset C} {σ τ : C → Yc} (h : ∀ c ∈ E, (σ c).1 = (τ c).1) : Zm W E σ = Zm W E τ := by
  unfold Zm lmarginal
  refine lintegral_congr fun y => hW.fst _ _ fun c => ?_
  by_cases hc : c ∈ Eᶜ
  · simp [Function.updateFinset, hc]
  · simp only [Function.updateFinset, hc, dite_false]
    exact h c (by simpa using hc)

lemma Zr_pos (E : Finset C) (σ : C → Yc) : 0 < (Zm W E σ).toReal :=
  ENNReal.toReal_pos (Zm_pos hW E σ).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (Zm_le hW E σ))

lemma Zr_le (E : Finset C) (σ : C → Yc) : (Zm W E σ).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (Zm_le hW E σ)

lemma Fr_nonneg (E : Finset C) (σ : C → Yc) : 0 ≤ Fr W E σ :=
  neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg (Zr_le hW E σ))

lemma Fr_meas (E : Finset C) : Measurable (Fr W E) := (Zm_meas hW E).ennreal_toReal.log.neg

lemma Zm_step_fst {E : Finset C} {c : C} (hc : c ∉ E) (σ : C → Yc) :
    Zm W E σ = ∫⁻ x, Zm W (insert c E) (Function.update σ c (x, 0)) ∂(stdγ ℕ) := by
  rw [Zm_step hW hc]
  have h1 : ∀ y : Yc, Zm W (insert c E) (Function.update σ c y) = Zm W (insert c E) (Function.update σ c (y.1, 0)) := fun y =>
    Zm_fst hW fun d _ => by by_cases hd : d = c <;> [subst hd; skip] <;> simp [*]
  simp only [h1]
  have h2 : Measurable fun x : Xc => Zm W (insert c E) (Function.update σ c (x, 0)) :=
    (Zm_meas hW _).comp ((measurable_update σ).comp (measurable_id.prodMk measurable_const))
  exact (measurePreserving_fst (μ := stdγ ℕ) (ν := stdγ ℕ)).lintegral_comp h2

lemma fr_meas (E : Finset C) (σ : C → Yc) (c : C) : Measurable (fr W E σ c) :=
  (((Zm_meas hW _).comp ((measurable_update σ).comp (measurable_id.prodMk measurable_const))).ennreal_toReal).div_const _

lemma fr_pos (E : Finset C) (σ : C → Yc) (c : C) (x : Xc) : 0 < fr W E σ c x := div_pos (Zr_pos hW _ _) (Zr_pos hW _ _)

lemma fr_le (E : Finset C) (σ : C → Yc) (c : C) (x : Xc) : fr W E σ c x ≤ ((Zm W E σ).toReal)⁻¹ := by
  rw [fr, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 ENNReal.toReal_nonneg) (Zr_le hW _ _)

lemma Zr_step {E : Finset C} {c : C} (hc : c ∉ E) (σ : C → Yc) :
    ∫ x, (Zm W (insert c E) (Function.update σ c (x, 0))).toReal ∂(stdγ ℕ) = (Zm W E σ).toReal := by
  rw [integral_toReal, ← Zm_step_fst hW hc]
  · exact ((Zm_meas hW _).comp ((measurable_update σ).comp (measurable_id.prodMk measurable_const))).aemeasurable
  · exact ae_of_all _ fun x => (Zm_le hW _ _).trans_lt ENNReal.one_lt_top

lemma fr_int {E : Finset C} {c : C} (hc : c ∉ E) (σ : C → Yc) : ∫ x, fr W E σ c x ∂(stdγ ℕ) = 1 := by
  unfold fr
  rw [integral_div, Zr_step hW hc, div_self (Zr_pos hW _ _).ne']

/-- `-ln ∫ e^{-F_{E ∪ c}} = F_E`。 -/
lemma Fr_step {E : Finset C} {c : C} (hc : c ∉ E) (σ : C → Yc) :
    -Real.log (∫ x, Real.exp (-Fr W (insert c E) (Function.update σ c (x, 0))) ∂(stdγ ℕ)) = Fr W E σ := by
  have h1 : ∀ x, Real.exp (-Fr W (insert c E) (Function.update σ c (x, 0))) =
      (Zm W (insert c E) (Function.update σ c (x, 0))).toReal := fun x => by
    rw [Fr, neg_neg, Real.exp_log (Zr_pos hW _ _)]
  simp only [h1]; rw [Zr_step hW hc, Fr]

end Z

/-! ### 走到停止 -/

/-- 竞争者在胞腔 `c` 上的噪声。 -/
noncomputable def Strat.cmp (S : Strat C) (E : Finset C) (σ : C → Yc) (c : C) : Yc :=
  (S.a c • (σ c).1 + S.b c • (σ c).2 + (S.g E σ c).c, 0)

/-- 代价。 -/
noncomputable def Strat.cost (S : Strat C) (W : (C → Yc) → ℝ≥0∞) (E : Finset C) (σ : C → Yc) (c : C) : ℝ≥0∞ :=
  ENNReal.ofReal (costf (S.a c) ‖S.g E σ c‖ (hc W E σ c))

/-- 从状态 `(E, ω')` 走到停止。 -/
noncomputable def Strat.run (S : Strat C) (W : (C → Yc) → ℝ≥0∞) (σ : C → Yc) :
    ℕ → Finset C → (C → Yc) → Finset C × (C → Yc) × ℝ≥0∞
  | 0, E, ω => (E, ω, 0)
  | n + 1, E, ω =>
    match S.nxt E σ with
    | none => (E, ω, 0)
    | some c =>
      let r := S.run W σ n (insert c E) (Function.update ω c (S.cmp E σ c))
      (r.1, r.2.1, r.2.2 + S.cost W E σ c)

/-- 终点的量：代价之和加 `F_{最终}(竞争者)`。`W` 是概率测度的权，`V` 是自由能的权（一般 `W ≤ V`）。 -/
noncomputable def Strat.val (S : Strat C) (W V : (C → Yc) → ℝ≥0∞) (n : ℕ) (E : Finset C) (ω σ : C → Yc) : ℝ≥0∞ :=
  (S.run W σ n E ω).2.2 + ENNReal.ofReal (Fr V (S.run W σ n E ω).1 (S.run W σ n E ω).2.1)

section run

variable {S : Strat C} {W V : (C → Yc) → ℝ≥0∞}

lemma val_stop {n : ℕ} {E : Finset C} {ω σ : C → Yc} (h : n = 0 ∨ S.nxt E σ = none) :
    S.val W V n E ω σ = ENNReal.ofReal (Fr V E ω) := by
  cases n with
  | zero => simp [Strat.val, Strat.run]
  | succ n =>
    have h1 : S.nxt E σ = none := h.resolve_left (Nat.succ_ne_zero n)
    simp [Strat.val, Strat.run, h1]

lemma val_some {n : ℕ} {E : Finset C} {ω σ : C → Yc} {c : C} (h : S.nxt E σ = some c) :
    S.val W V (n + 1) E ω σ = S.val W V n (insert c E) (Function.update ω c (S.cmp E σ c)) σ + S.cost W E σ c := by
  simp only [Strat.val, Strat.run, h]
  ring

variable (hW : Wt W)

include hW

lemma hc_meas (E : Finset C) (c : C) : Measurable fun σ => hc W E σ c := by
  have h1 : Measurable fun p : (C → Yc) × Xc => fr W E p.1 c p.2 := by
    have h2 : Measurable fun p : (C → Yc) × Xc => Function.update p.1 c ((p.2, 0) : Yc) :=
      measurable_pi_iff.2 fun d => by
        by_cases hd : d = c
        · subst hd; simp only [Function.update_self]; exact measurable_snd.prodMk measurable_const
        · simp only [Function.update_of_ne hd]; exact (measurable_pi_apply d).comp measurable_fst
    exact ((Zm_meas hW _).comp h2).ennreal_toReal.div ((Zm_meas hW E).comp measurable_fst).ennreal_toReal
  exact ((h1.mul h1.log).stronglyMeasurable.integral_prod_right').measurable

lemma costf_meas (a : ℝ) : Measurable fun p : ℝ × ℝ => costf a p.1 p.2 := by
  unfold costf
  refine Measurable.ite ?_ measurable_snd ?_
  · by_cases ha : a = 1
    · simp only [ha, true_and]; exact measurable_fst (measurableSet_singleton 0)
    · simp [ha]
  · split_ifs <;> fun_prop

lemma cost_meas (E : Finset C) (c : C) : Measurable fun σ => S.cost W E σ c :=
  ((costf_meas hW (S.a c)).comp ((S.gn_meas E c).prodMk (hc_meas hW E c))).ennreal_ofReal

omit hW in
lemma cmp_meas (E : Finset C) (c : C) : Measurable fun σ => S.cmp E σ c := by
  have h1 : Measurable fun σ : C → Yc => σ c := measurable_pi_apply c
  exact (((h1.fst.const_smul (S.a c)).add (h1.snd.const_smul (S.b c))).add (S.g_meas E c)).prodMk measurable_const

/-- 可测性。 -/
lemma val_meas (hV : Wt V) : ∀ (n : ℕ) (E : Finset C) (w : (C → Yc) → C → Yc), Measurable w →
    Measurable fun σ => S.val W V n E (w σ) σ
  | 0, E, w, hw => by
    simp only [val_stop (S := S) (Or.inl rfl)]
    exact ((Fr_meas hV E).comp hw).ennreal_ofReal
  | n + 1, E, w, hw => by
    have h1 : (fun σ => S.val W V (n + 1) E (w σ) σ) = fun σ =>
        (if S.nxt E σ = none then ENNReal.ofReal (Fr V E (w σ)) else 0) + ∑ c : C, if S.nxt E σ = some c then
          S.val W V n (insert c E) (Function.update (w σ) c (S.cmp E σ c)) σ + S.cost W E σ c else 0 := by
      funext σ
      rcases h : S.nxt E σ with _ | c
      · rw [val_stop (Or.inr h)]; simp
      · rw [val_some h]
        simp [Option.some.injEq]
    rw [h1]
    refine Measurable.add (Measurable.ite (S.nxt_meas E none) ((Fr_meas hV E).comp hw).ennreal_ofReal measurable_const)
      (Finset.measurable_sum _ fun c _ => Measurable.ite (S.nxt_meas E (some c)) (Measurable.add ?_ (cost_meas hW E c)) measurable_const)
    refine val_meas hV n (insert c E) (fun σ => Function.update (w σ) c (S.cmp E σ c)) (measurable_pi_iff.2 fun d => ?_)
    by_cases hd : d = c
    · subst hd; simp only [Function.update_self]; exact cmp_meas E d
    · simp only [Function.update_of_ne hd]; exact (measurable_pi_apply d).comp hw

omit hW in
/-- 同一状态下，`g`、`cmp` 只依赖已揭示的部分（与本胞腔的噪声）。 -/
lemma cmp_dep {E : Finset C} {σ τ : C → Yc} (h : ∀ c ∈ E, σ c = τ c) {c : C} (hc : σ c = τ c) :
    S.cmp E σ c = S.cmp E τ c := by
  rw [Strat.cmp, Strat.cmp, S.g_dep E σ τ h, hc]

lemma hc_dep {E : Finset C} {σ τ : C → Yc} (h : ∀ c ∈ E, σ c = τ c) (c : C) : hc W E σ c = hc W E τ c := by
  unfold hc; congr 1; funext x
  rw [fr, fr, Zm_dep hW h]
  congr 2
  refine Zm_dep hW fun d hd => ?_
  by_cases hdc : d = c
  · subst hdc; simp
  · simp only [Function.update_of_ne hdc]; exact h d ((Finset.mem_insert.1 hd).resolve_left hdc)

lemma cost_dep {E : Finset C} {σ τ : C → Yc} (h : ∀ c ∈ E, σ c = τ c) (c : C) :
    S.cost W E σ c = S.cost W E τ c := by
  rw [Strat.cost, Strat.cost, S.g_dep E σ τ h, hc_dep hW h]

/-- 一个胞腔：`Z_E F_E(ω') ≤ ∫ Z_{E ∪ c}(σ, y) F_{E ∪ c}(ω', cmp) dy + Z_E · 代价`。 -/
lemma cell_le (hV : Wt V) {E : Finset C} {c : C} (hc' : c ∉ E) (σ ω : C → Yc) :
    Zm W E σ * ENNReal.ofReal (Fr V E ω) ≤
      ∫⁻ y, Zm W (insert c E) (Function.update σ c y) *
        ENNReal.ofReal (Fr V (insert c E) (Function.update ω c (S.cmp E (Function.update σ c y) c))) ∂γY +
        Zm W E σ * S.cost W E σ c := by
  have hZ0 := Zm_pos hW E σ
  have hZt : Zm W E σ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Zm_le hW E σ)
  set U : Xc → ℝ := fun x => Fr V (insert c E) (Function.update ω c (x, 0)) with hU
  have hUm : Measurable U := (Fr_meas hV _).comp ((measurable_update ω).comp (measurable_id.prodMk measurable_const))
  have h1 := GCell.one_cell_cost (G := lsCell) (f := fr W E σ c) (U := U) (fr_meas hW E σ c) (fr_pos hW E σ c)
    (fr_le hW E σ c) (fr_int hW hc' σ) hUm (fun x => Fr_nonneg hV _ _) (S.ab c) (S.b1 c) (S.g E σ c) (S.g_zero E σ c)
  have h2 : -Real.log (∫ x, Real.exp (-U x) ∂(lsCell).γ) = Fr V E ω := Fr_step hV hc' ω
  rw [h2] at h1
  refine (mul_le_mul_right h1 _).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) le_rfl
  have hg : ∀ y, S.g E (Function.update σ c y) c = S.g E σ c := fun y =>
    congrFun (S.g_dep E (Function.update σ c y) σ fun d hd =>
      Function.update_of_ne (fun h : d = c => hc' (h ▸ hd)) _ _) c
  have hm : Measurable fun y : Yc => U (S.a c • y.1 + S.b c • y.2 + (S.g E σ c).c) :=
    hUm.comp (((measurable_fst.const_smul (S.a c)).add (measurable_snd.const_smul (S.b c))).add_const _)
  have hm2 : Measurable fun y : Yc => ENNReal.ofReal (fr W E σ c y.1 * U (S.a c • y.1 + S.b c • y.2 + (S.g E σ c).c)) :=
    (((fr_meas hW E σ c).comp measurable_fst).mul hm).ennreal_ofReal
  have e1 := lintegral_prod (μ := stdγ ℕ) (ν := stdγ ℕ) _ hm2.aemeasurable
  show Zm W E σ * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (fr W E σ c x * U (S.a c • x + S.b c • y + (S.g E σ c).c)) ∂(stdγ ℕ) ∂(stdγ ℕ) = _
  rw [← e1, ← lintegral_const_mul _ hm2]
  refine lintegral_congr fun y => ?_
  have e2 : Function.update ω c (S.cmp E (Function.update σ c y) c) =
      Function.update ω c (S.a c • y.1 + S.b c • y.2 + (S.g E σ c).c, 0) := by
    rw [Strat.cmp, hg, Function.update_self]
  have e3 : Zm W (insert c E) (Function.update σ c y) = Zm W (insert c E) (Function.update σ c (y.1, 0)) :=
    Zm_fst hW fun d _ => by by_cases hd : d = c <;> [subst hd; skip] <;> simp [*]
  rw [e2, e3, ENNReal.ofReal_mul (fr_pos hW E σ c _).le, ← mul_assoc]
  congr 1
  rw [fr, ENNReal.ofReal_div_of_pos (Zr_pos hW E σ), ENNReal.ofReal_toReal hZt, ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (Zm_le hW _ _)), ENNReal.mul_div_cancel hZ0.ne' hZt]

lemma lm_const {E : Finset C} {σ : C → Yc} {f : (C → Yc) → ℝ≥0∞} {k : ℝ≥0∞} (hk : ∀ τ, (∀ c ∈ E, σ c = τ c) → f τ = k * W τ) :
    (∫⋯∫⁻_Eᶜ, f ∂fun _ => γY) σ = k * Zm W E σ := by
  unfold Zm lmarginal
  rw [← lintegral_const_mul]
  · refine lintegral_congr fun y => hk _ fun c hc => ?_
    simp [Function.updateFinset, hc]
  · exact hW.meas.comp measurable_updateFinset

/-- **竞争者的归纳。** -/
theorem main_le (hV : Wt V) : ∀ (n : ℕ) (E : Finset C) (ω σ : C → Yc),
    Zm W E σ * ENNReal.ofReal (Fr V E ω) ≤ (∫⋯∫⁻_Eᶜ, (fun τ => S.val W V n E ω τ * W τ) ∂fun _ => γY) σ
  | 0, E, ω, σ => by
    rw [lm_const hW (k := ENNReal.ofReal (Fr V E ω)) fun τ _ => by rw [val_stop (Or.inl rfl)], mul_comm]
  | n + 1, E, ω, σ => by
    rcases h : S.nxt E σ with _ | c
    · rw [lm_const hW (k := ENNReal.ofReal (Fr V E ω)) fun τ hτ => by
        rw [val_stop (Or.inr (by rw [← S.nxt_dep E σ τ hτ]; exact h))], mul_comm]
    · have hc' := S.nxt_new E σ c h
      have e1 : (Eᶜ : Finset C) = insert c (insert c E)ᶜ := by
        ext x; simp only [Finset.mem_compl, Finset.mem_insert, not_or]
        by_cases hx : x = c
        · simp [hx, hc']
        · simp [hx]
      have hm : Measurable fun τ => S.val W V (n + 1) E ω τ * W τ := (val_meas hW hV (n + 1) E (fun _ => ω) measurable_const).mul hW.meas
      rw [e1, lmarginal_insert _ hm (by simp)]
      -- 内层
      have key : ∀ y : Yc, Zm W (insert c E) (Function.update σ c y) *
            ENNReal.ofReal (Fr V (insert c E) (Function.update ω c (S.cmp E (Function.update σ c y) c))) +
            S.cost W E σ c * Zm W (insert c E) (Function.update σ c y) ≤
          (∫⋯∫⁻_(insert c E)ᶜ, (fun τ => S.val W V (n + 1) E ω τ * W τ) ∂fun _ => γY) (Function.update σ c y) := by
        intro y
        set σy := Function.update σ c y with hσy
        have hE : ∀ d ∈ E, σ d = σy d := fun d hd => (Function.update_of_ne (fun h : d = c => hc' (h ▸ hd)) _ _).symm
        have h1 := main_le hV n (insert c E) (Function.update ω c (S.cmp E σy c)) σy
        refine (add_le_add h1 (le_of_eq (lm_const hW (E := insert c E) (σ := σy) (f := fun τ => S.cost W E σ c * W τ) fun _ _ => rfl).symm)).trans
          (le_of_eq ?_)
        unfold lmarginal
        rw [← lintegral_add_left]
        · refine lintegral_congr fun z => ?_
          set τ := Function.updateFinset σy (insert c E)ᶜ z with hτ
          have hτE : ∀ d ∈ insert c E, σy d = τ d := fun d hd => by
            have h5 : d ∉ (insert c E)ᶜ := by rw [Finset.mem_compl, not_not]; exact hd
            rw [hτ, Function.updateFinset, dif_neg h5]
          have hτ' : ∀ d ∈ E, σ d = τ d := fun d hd => (hE d hd).trans (hτE d (Finset.mem_insert_of_mem hd))
          have h2 : S.nxt E τ = some c := by rw [← S.nxt_dep E σ τ hτ']; exact h
          show S.val W V n (insert c E) (Function.update ω c (S.cmp E σy c)) τ * W τ + S.cost W E σ c * W τ =
            S.val W V (n + 1) E ω τ * W τ
          rw [val_some h2, add_mul, ← cost_dep hW hτ' c, cmp_dep (S := S) (fun d hd => hτE d (Finset.mem_insert_of_mem hd)) (hτE c (Finset.mem_insert_self _ _))]
        · exact ((val_meas hW hV n (insert c E) (fun _ => _) measurable_const).mul hW.meas).comp measurable_updateFinset
      refine le_trans (cell_le (S := S) hW hV hc' σ ω) (le_trans (le_of_eq ?_) (lintegral_mono key))
      rw [lintegral_add_right, lintegral_const_mul]
      · rw [← Zm_step hW hc', mul_comm (S.cost W E σ c)]
      · exact (Zm_meas hW _).comp (measurable_update σ)
      · exact ((Zm_meas hW _).comp (measurable_update σ)).const_mul _

end run

end Reveal

end ConformalPhi4
