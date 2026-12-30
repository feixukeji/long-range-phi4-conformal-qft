/-
插入的一步重整化群的主项与余项（引理 9.3）。

* `PairBd τ`：成对的范数系。`𝔽 × Bool` 上的泛函 `a` 是两个泛函 `a₀, a₁`，`PairBd τ X a A` 表示
  `max(‖a₀‖, ‖a₁‖) + τ ‖a₁ - a₀‖ ≤ A`。它次可乘，所以一般的 `bd_Knew` 直接可用。
* `pairEst`：位 `false` 的一组数据中只留含锚块 `y` 的聚合物，去掉 `P`、抽取函数与边界修正。
* `Knew_main`：位 `false` 时一步之后的活动度就是主项 `𝓛⁰`。
* `bd_rest`：余项 `𝓛 - 𝓛⁰` 的范数 `≤ kNew / τ`，其中一切小量放大 `1 + τ` 倍。
-/
import ConformalPhi4.InsGas
import ConformalPhi4.FunBound
import ConformalPhi4.ConnStep

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Ins

open Polymer Cluster Extraction Reblock ActBound Step

open Classical in
section

variable {ι 𝔽 R : Type*} [CommRing R]

/-- 成对的范数。 -/
def PairBd (Bd : Finset ι → (𝔽 → ℝ) → ℝ → Prop) (τ : ℝ) (X : Finset ι) (a : 𝔽 × Bool → ℝ) (A : ℝ) :
    Prop :=
  ∃ m d, 0 ≤ m ∧ 0 ≤ d ∧ m + τ * d ≤ A ∧ Bd X (fun φ => a (φ, false)) m ∧
    Bd X (fun φ => a (φ, true)) m ∧ Bd X (fun φ => a (φ, true) - a (φ, false)) d

variable {Bd : Finset ι → (𝔽 → ℝ) → ℝ → Prop} {τ : ℝ}

theorem pairNormSys (h : NormSys Bd) (hτ : 0 ≤ τ) : NormSys (PairBd Bd τ) where
  zero := fun X => ⟨0, 0, le_rfl, le_rfl, by simp, h.zero X, h.zero X, by
    simp only [Pi.zero_apply, sub_zero]; exact h.zero X⟩
  one := ⟨1, 0, zero_le_one, le_rfl, by simp, h.one, h.one, by
    simp only [Pi.one_apply, sub_self]; exact h.zero ∅⟩
  add := by
    rintro X a b A B ⟨m, d, h1, h2, h3, h4, h5, h6⟩ ⟨m', d', h1', h2', h3', h4', h5', h6'⟩
    refine ⟨m + m', d + d', by linarith, by linarith, by linarith, h.add h4 h4', h.add h5 h5', ?_⟩
    have h7 := h.add h6 h6'
    have h8 : ((fun φ => a (φ, true) - a (φ, false)) + fun φ => b (φ, true) - b (φ, false)) =
        fun φ => (a + b) (φ, true) - (a + b) (φ, false) := by
      funext φ; simp only [Pi.add_apply]; ring
    rwa [h8] at h7
  smul := by
    rintro X a A c ⟨m, d, h1, h2, h3, h4, h5, h6⟩
    refine ⟨|c| * m, |c| * d, mul_nonneg (abs_nonneg c) h1, mul_nonneg (abs_nonneg c) h2, ?_,
      h.smul c h4, h.smul c h5, ?_⟩
    · calc _ = |c| * (m + τ * d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg c)
    · have h7 := h.smul c h6
      have h8 : (fun φ => c * (a (φ, true) - a (φ, false))) =
          fun φ => c * a (φ, true) - c * a (φ, false) := by funext φ; ring
      rwa [h8] at h7
  mono := by
    rintro X a A B ⟨m, d, h1, h2, h3, h4⟩ hAB
    exact ⟨m, d, h1, h2, h3.trans hAB, h4⟩
  mul := by
    rintro X Y a b A B hXY ⟨m, d, h1, h2, h3, h4, h5, h6⟩ ⟨m', d', h1', h2', h3', h4', h5', h6'⟩
    refine ⟨m * m', d * m' + m * d', by positivity, by positivity, ?_, h.mul hXY h4 h4',
      h.mul hXY h5 h5', ?_⟩
    · have h7 : (m + τ * d) * (m' + τ * d') ≤ A * B :=
        mul_le_mul h3 h3' (by positivity) (le_trans (by positivity) h3)
      have h8 : 0 ≤ τ * d * (τ * d') := by positivity
      calc _ ≤ (m + τ * d) * (m' + τ * d') := by nlinarith
        _ ≤ _ := h7
    · have h7 := h.add (h.mul hXY h6 h5') (h.mul hXY h4 h6')
      have h8 : ((fun φ => a (φ, true) - a (φ, false)) * fun φ => b (φ, true)) +
          ((fun φ => a (φ, false)) * fun φ => b (φ, true) - b (φ, false)) =
          fun φ => (a * b) (φ, true) - (a * b) (φ, false) := by
        funext φ; simp only [Pi.add_apply, Pi.mul_apply]; ring
      rwa [h8] at h7

/-- 位 `false` 上为零的泛函。 -/
lemma pair_of_zero (h : NormSys Bd) (hτ : 0 ≤ τ) {X : Finset ι} {a : 𝔽 × Bool → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (h0 : ∀ φ, a (φ, false) = 0) (h1 : Bd X (fun φ => a (φ, true)) A)
    (hB : (1 + τ) * A ≤ B) : PairBd Bd τ X a B := by
  refine ⟨A, A, hA, hA, by linarith, ?_, h1, ?_⟩
  · simp only [h0]; exact h.nonneg_bd X hA
  · simp only [h0, sub_zero]; exact h1

/-- 两个位上相同的泛函。 -/
lemma pair_of_eq (h : NormSys Bd) {X : Finset ι} {a : 𝔽 × Bool → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (h0 : ∀ φ, a (φ, false) = a (φ, true)) (h1 : Bd X (fun φ => a (φ, true)) A) (hB : A ≤ B) :
    PairBd Bd τ X a B := by
  refine ⟨A, 0, hA, le_rfl, by simpa using hB, ?_, h1, ?_⟩
  · simp only [h0]; exact h1
  · simp only [h0, sub_self]; exact h.zero X

variable {T : ι → ι → Prop} {q : ι → ι} {Λ Fz Um : Finset ι} {Sm : Finset (Finset ι)}
  {𝔼 : R → ℝ} {v : 𝔽 → ι → ℝ} {K : 𝔽 → Finset ι → R} {P : 𝔽 → ι → R}
  {f fi : 𝔽 → Finset ι → ι → ℝ} {v'' : 𝔽 → ι → ℝ} {cst : ι → ℝ} {C p ρ : ℝ} {k : Finset ι → ℝ}

/-- 一致地除去 `K` 的非插入部分。 -/
noncomputable def Kb (y : ι) (K : 𝔽 → Finset ι → R) (r : 𝔽 × Bool) (X : Finset ι) : R :=
  if y ∈ X then K r.1 X else if r.2 then K r.1 X else 0

noncomputable def Pb (P : 𝔽 → ι → R) (r : 𝔽 × Bool) (i : ι) : R := if r.2 then P r.1 i else 0

noncomputable def fb (f : 𝔽 → Finset ι → ι → ℝ) (r : 𝔽 × Bool) (W : Finset ι) (l : ι) : ℝ :=
  if r.2 then f r.1 W l else 1

noncomputable def vb (q : ι → ι) (Λ : Finset ι) (v v'' : 𝔽 → ι → ℝ) (cst : ι → ℝ) (r : 𝔽 × Bool)
    (l : ι) : ℝ := if r.2 then v'' r.1 l else (cst l)⁻¹ * vL q Λ (v r.1) l

/-- 放大了的数值界。 -/
noncomputable def kb' (y : ι) (τ : ℝ) (k : Finset ι → ℝ) (X : Finset ι) : ℝ :=
  if y ∈ X then k X else (1 + τ) * k X

lemma P₃_false (hc : ∀ l, 0 < cst l) (φ : 𝔽) (l : ι) :
    P₃ q Λ Sm (v φ) (fb f (φ, false)) (vb q Λ v v'' cst (φ, false)) cst l = 0 := by
  have h1 : newW (vL q Λ (v φ)) (fb f (φ, false)) Sm l = vL q Λ (v φ) l := by
    rw [newW]; simp [fb]
  rw [P₃, h1, vb]
  simp only [Bool.false_eq_true, if_false]
  rw [← mul_assoc, mul_inv_cancel₀ (hc l).ne', one_mul, sub_self]

lemma wt_one_sub (A : Finset ι) : wt (fun _ : ι => (1 : ℝ)) A - 1 = 0 := by simp [wt]

/-- **成对数据的单项估计。** -/
theorem pairEst (hN : NormSys Bd) (hτ : 0 ≤ τ)
    (h : Est Bd T q Λ Fz Um Sm 𝔼 v K P f fi v'' cst C p ρ k) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hρ : 0 ≤ ρ) (hk : ∀ X, 0 ≤ k X) (h𝔼 : 𝔼 0 = 0) (y : ι) :
    Est (PairBd Bd τ) T q Λ Fz Um Sm 𝔼 (fun r => v r.1) (Kb y K) (Pb P) (fb f) (fb fi)
      (vb q Λ v v'' cst) cst C ((1 + τ) * p) ((1 + τ) * ρ) (kb' y τ k) where
  fluct := by
    intro 𝒞 h𝒞 hV hne
    have h1 := h.fluct 𝒞 h𝒞 hV hne
    have hw0 : ∀ a, 0 ≤ w1 Fz Um C p k a := by
      rintro (X | i)
      · exact mul_nonneg (pow_nonneg hC _) (hk X)
      · simp only [w1, Sum.elim_inr]; split_ifs <;> positivity
    have hw : ∀ a, w1 Fz Um C p k a ≤ w1 Fz Um C ((1 + τ) * p) (kb' y τ k) a := by
      rintro (X | i)
      · simp only [w1, Sum.elim_inl, kb']
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC _)
        split_ifs
        · exact le_rfl
        · nlinarith [hk X]
      · simp only [w1, Sum.elim_inr]
        split_ifs
        · refine mul_le_mul_of_nonneg_left ?_ hC; nlinarith
        · exact le_rfl
    have hA0 : 0 ≤ ∏ a ∈ 𝒞, w1 Fz Um C p k a := prod_nonneg fun a _ => hw0 a
    by_cases hall : ∀ a ∈ 𝒞, ∃ X, a = Sum.inl X ∧ y ∈ X
    · refine pair_of_eq hN hA0 (fun φ => ?_) ?_ (prod_le_prod (fun a _ => hw0 a) fun a _ => hw a)
      · have h2 : 𝒞.toRight = ∅ := by
          refine eq_empty_of_forall_notMem fun i hi => ?_
          obtain ⟨X, hX, _⟩ := hall _ (mem_toRight.1 hi)
          exact absurd hX (by simp)
        have h3 : ∀ X ∈ 𝒞.toLeft, y ∈ X := fun X hX => by
          obtain ⟨X', hX', h4⟩ := hall _ (mem_toLeft.1 hX)
          exact Sum.inl.inj hX' ▸ h4
        simp only [wgt, h2, prod_empty]
        have h5 : ∏ X ∈ 𝒞.toLeft, Kb y K (φ, false) X = ∏ X ∈ 𝒞.toLeft, Kb y K (φ, true) X :=
          prod_congr rfl fun X hX => by simp only [Kb, if_pos (h3 X hX)]
        rw [h5]
      · have h2 : (fun φ => wgt q T Λ 𝔼 (v φ) (Kb y K (φ, true)) (Pb P (φ, true)) 𝒞) =
            fun φ => wgt q T Λ 𝔼 (v φ) (K φ) (P φ) 𝒞 := by
          funext φ
          congr 1
          funext X; simp [Kb]
        exact h2 ▸ h1
    · push Not at hall
      obtain ⟨a, ha, hna⟩ := hall
      refine pair_of_zero hN hτ hA0 (fun φ => ?_) ?_ ?_
      · show wgt q T Λ 𝔼 (v φ) (Kb y K (φ, false)) (Pb P (φ, false)) 𝒞 = 0
        rw [wgt]
        have h2 : (∏ X ∈ 𝒞.toLeft, Kb y K (φ, false) X) * ∏ i ∈ 𝒞.toRight, Pb P (φ, false) i = 0 := by
          rcases a with X | i
          · have h3 : y ∉ X := fun h4 => hna X rfl h4
            rw [prod_eq_zero (mem_toLeft.2 ha) (by simp [Kb, h3]), zero_mul]
          · rw [prod_eq_zero (mem_toRight.2 ha) (by simp [Pb]), mul_zero]
        rw [h2, h𝔼, zero_mul, ite_self]
      · have h2 : (fun φ => wgt q T Λ 𝔼 (v φ) (Kb y K (φ, true)) (Pb P (φ, true)) 𝒞) =
            fun φ => wgt q T Λ 𝔼 (v φ) (K φ) (P φ) 𝒞 := by
          funext φ
          congr 1
          funext X; simp [Kb]
        exact h2 ▸ h1
      · rw [← mul_prod_erase 𝒞 _ ha, ← mul_prod_erase 𝒞 (w1 Fz Um C ((1 + τ) * p) (kb' y τ k)) ha,
          ← mul_assoc]
        refine mul_le_mul (le_of_eq ?_) (prod_le_prod (fun a _ => hw0 a) fun a _ => hw a)
          (prod_nonneg fun a _ => hw0 a) ((hw0 a).trans (hw a))
        rcases a with X | i
        · have h3 : y ∉ X := fun h4 => hna X rfl h4
          simp only [w1, Sum.elim_inl, kb', if_neg h3]; ring
        · simp only [w1, Sum.elim_inr]; split_ifs <;> ring
  noP := by
    rintro ⟨φ, b⟩ i hi hiU
    simp only [Pb]; split_ifs
    · exact h.noP φ i hi hiU
    · rfl
  extrPos := by
    intro 𝒲 h𝒲 hne
    have h1 := h.extrPos 𝒲 h𝒲 hne
    refine pair_of_zero hN hτ (pow_nonneg hρ 𝒲.card) (fun φ => ?_) ?_ ?_
    · obtain ⟨W, hW⟩ := hne
      refine mul_eq_zero_of_right _ (prod_eq_zero hW ?_)
      have : fb f (φ, false) W = fun _ => (1 : ℝ) := by funext l; simp [fb]
      simp only [this, wt_one_sub]
    · have h2 : ∀ φ, fb f (φ, true) = f φ := fun φ => by funext W l; simp [fb]
      simpa only [h2] using h1
    · rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ _)
      exact le_self_pow₀ (by linarith) hne.card_pos.ne'
  extrNeg := by
    intro 𝒲 h𝒲 hne A hA
    have h1 := h.extrNeg 𝒲 h𝒲 hne A hA
    refine pair_of_zero hN hτ (pow_nonneg hρ 𝒲.card) (fun φ => ?_) ?_ ?_
    · obtain ⟨W, hW⟩ := hne
      refine mul_eq_zero_of_right _ (prod_eq_zero hW ?_)
      have : fb fi (φ, false) W = fun _ => (1 : ℝ) := by funext l; simp [fb]
      simp only [this, wt_one_sub]
    · have h2 : ∀ φ, fb f (φ, true) = f φ := fun φ => by funext W l; simp [fb]
      have h3 : ∀ φ, fb fi (φ, true) = fi φ := fun φ => by funext W l; simp [fb]
      simpa only [h2, h3] using h1
    · rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ _)
      exact le_self_pow₀ (by linarith) hne.card_pos.ne'
  bdry := by
    intro l hl
    have h1 := h.bdry l hl
    refine pair_of_zero hN hτ hρ (fun φ => P₃_false h.cst_pos φ l) ?_ le_rfl
    have h2 : ∀ φ, fb f (φ, true) = f φ := fun φ => by funext W l; simp [fb]
    have h3 : ∀ φ, vb q Λ v v'' cst (φ, true) = v'' φ := fun φ => by funext l; simp [vb]
    simpa only [h2, h3] using h1
  noBdry := by
    rintro ⟨φ, b⟩ l hl hln
    cases b
    · exact P₃_false h.cst_pos φ l
    · have h2 : fb f (φ, true) = f φ := by funext W l; simp [fb]
      have h3 : vb q Λ v v'' cst (φ, true) = v'' φ := by funext l; simp [vb]
      rw [h2, h3]; exact h.noBdry φ l hl hln
  cst_pos := h.cst_pos
  cst_ge := h.cst_ge
  cst_one := h.cst_one

/-! ### 主项 -/

/-- 单个聚合物的积分权。 -/
lemma wgt_single {v : ι → ℝ} {K : Finset ι → R} {P : ι → R} (X : Finset ι) :
    wgt q T Λ 𝔼 v K P {Sum.inl X} = 𝔼 (K X) * wt v (units q Λ (X.image q) \ X) := by
  have h1 : ({Sum.inl X} : Finset (Finset ι ⊕ ι)).toLeft = {X} := by ext Y; simp
  have h2 : ({Sum.inl X} : Finset (Finset ι ⊕ ι)).toRight = ∅ := by ext i; simp
  have h3 : Ok T ({Sum.inl X} : Finset (Finset ι ⊕ ι)) := by
    refine ⟨fun a ha b hb hne => ?_, by rw [h2]; exact disjoint_empty_left _⟩
    rw [h1, mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hne
  have h4 : supp (cl q) ({Sum.inl X} : Finset (Finset ι ⊕ ι)) = X.image q := by
    rw [supp, singleton_biUnion]; rfl
  have h5 : occ ({Sum.inl X} : Finset (Finset ι ⊕ ι)) = X := by
    rw [occ, h1, h2, union_empty, U, singleton_biUnion]; rfl
  rw [wgt, if_pos h3, h1, h2, h4, h5, prod_singleton, prod_empty, mul_one]

/-- 只有含锚块的聚合物有活动度、没有 `P` 时，`𝒮` 只有单个聚合物的项。 -/
lemma 𝒮_single (hrefl : ∀ x, T x x) (h𝔼 : 𝔼 0 = 0) {y : ι} {v : ι → ℝ} {K : Finset ι → R}
    {P : ι → R} (hK : ∀ X, y ∉ X → K X = 0) (hP : ∀ i, P i = 0) (Y : Finset ι) :
    𝒮 q T T Λ 𝔼 v K P Y = ∑ X ∈ (polys Λ).filter (fun X => y ∈ X ∧ X.image q = Y),
      𝔼 (K X) * wt v (units q Λ Y \ X) := by
  have hsing := fun X => wgt_single (T := T) (q := q) (Λ := Λ) (𝔼 := 𝔼) (v := v) (K := K) (P := P) X
  have h1 : ∑ X ∈ (polys Λ).filter (fun X => y ∈ X ∧ X.image q = Y),
      𝔼 (K X) * wt v (units q Λ Y \ X) =
      ∑ 𝒞 ∈ ((polys Λ).filter (fun X => y ∈ X ∧ X.image q = Y)).image
        (fun X => ({Sum.inl X} : Finset (Finset ι ⊕ ι))), wgt q T Λ 𝔼 v K P 𝒞 := by
    rw [sum_image fun X _ X' _ h => Sum.inl.inj (singleton_injective h)]
    refine sum_congr rfl fun X hX => ?_
    rw [hsing, (mem_filter.1 hX).2.2]
  rw [h1, 𝒮, act]
  symm
  refine sum_subset (fun 𝒞 h𝒞 => ?_) fun 𝒞 h𝒞 hn => ?_
  · obtain ⟨X, hX, rfl⟩ := mem_image.1 h𝒞
    obtain ⟨h2, _, h3⟩ := mem_filter.1 hX
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 (by simpa using h2)),
      conn_singleton _ _⟩, ?_⟩
    rw [supp, singleton_biUnion]; exact h3
  · obtain ⟨h2, h3⟩ := mem_filter.1 h𝒞
    obtain ⟨h4, h5⟩ := mem_filter.1 h2
    have h6 := mem_powerset.1 h4
    rw [wgt]
    split_ifs with hok
    swap
    · rfl
    have hz : ∀ {u : R}, u = 0 → 𝔼 u * wt v (units q Λ (supp (cl q) 𝒞) \ occ 𝒞) = 0 := by
      rintro _ rfl; rw [h𝔼, zero_mul]
    by_cases hR : 𝒞.toRight.Nonempty
    · obtain ⟨i, hi⟩ := hR
      exact hz (by rw [prod_eq_zero hi (hP i), mul_zero])
    rw [not_nonempty_iff_eq_empty] at hR
    by_cases hL : ∃ X ∈ 𝒞.toLeft, y ∉ X
    · obtain ⟨X, hX, hyX⟩ := hL
      exact hz (by rw [prod_eq_zero hX (hK X hyX), zero_mul])
    push Not at hL
    obtain ⟨a, ha⟩ := h5.1
    rcases a with X | i
    swap
    · exact absurd (mem_toRight.2 ha) (by rw [hR]; exact notMem_empty _)
    refine absurd (mem_image.2 ⟨X, ?_, ?_⟩) hn
    · have h7 : 𝒞 = {Sum.inl X} := by
        refine eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩
        rcases b with X' | i
        · by_contra hne
          have hne' : X ≠ X' := fun h => hne (h ▸ rfl)
          exact hok.1 X (mem_toLeft.2 ha) X' (mem_toLeft.2 hb) hne' y (hL X (mem_toLeft.2 ha)) y
            (hL X' (mem_toLeft.2 hb)) (hrefl y)
        · exact absurd (mem_toRight.2 hb) (by rw [hR]; exact notMem_empty _)
      refine mem_filter.2 ⟨by simpa using h6 ha, hL X (mem_toLeft.2 ha), ?_⟩
      rw [← h3, h7, supp, singleton_biUnion]; rfl
    · symm
      refine eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩
      rcases b with X' | i
      · by_contra hne
        have hne' : X ≠ X' := fun h => hne (h ▸ rfl)
        exact hok.1 X (mem_toLeft.2 ha) X' (mem_toLeft.2 hb) hne' y (hL X (mem_toLeft.2 ha)) y
          (hL X' (mem_toLeft.2 hb)) (hrefl y)
      · exact absurd (mem_toRight.2 hb) (by rw [hR]; exact notMem_empty _)

/-- 抽取函数为零、只有含锚块的活动度时，抽取不改变活动度。 -/
lemma extr_single (hrefl : ∀ x, T x x) {Λ : Finset ι} {y : ι} {w : ι → ℝ} {S : Finset ι → ℝ}
    (hS : ∀ Y, y ∉ Y → S Y = 0) (hS' : ∀ Y ∉ polys Λ, S Y = 0) (Y : Finset ι) :
    extr T Λ w S (fun _ _ => 1) (fun _ _ => 1) Sm Y = S Y := by
  have hKt : ∀ Y, Kt T w S (fun _ _ => 1) Sm Y = S Y := by
    intro Y
    rw [Kt, Jp, act, sum_eq_zero, mul_zero, sub_zero]
    intro 𝒲 h𝒲
    obtain ⟨W, hW⟩ := (mem_filter.1 (mem_filter.1 h𝒲).1).2.1
    exact prod_eq_zero hW (wt_one_sub W)
  have hterm : ∀ 𝒞 : Finset (Finset ι ⊕ Finset ι), 𝒞.Nonempty →
      (∀ Y, 𝒞 ≠ {Sum.inl Y}) → term T w S (fun _ _ => 1) (fun _ _ => 1) Sm 𝒞 = 0 := by
    intro 𝒞 hne h1
    rw [term]
    split_ifs with hV
    swap
    · rfl
    by_cases hR : 𝒞.toRight.Nonempty
    · obtain ⟨W, hW⟩ := hR
      rw [prod_eq_zero hW (wt_one_sub _), mul_zero]
    rw [not_nonempty_iff_eq_empty] at hR
    by_cases hL : ∃ X ∈ 𝒞.toLeft, y ∉ X
    · obtain ⟨X, hX, hyX⟩ := hL
      rw [prod_eq_zero hX (by rw [hKt, hS X hyX]), mul_zero, zero_mul]
    push Not at hL
    obtain ⟨a, ha⟩ := hne
    rcases a with X | i
    swap
    · exact absurd (mem_toRight.2 ha) (by rw [hR]; exact notMem_empty _)
    refine absurd (eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩) (h1 X)
    rcases b with X' | i
    · by_contra hne
      have hne' : X ≠ X' := fun h => hne (h ▸ rfl)
      exact hV.1 X (mem_toLeft.2 ha) X' (mem_toLeft.2 hb) hne' y (hL X (mem_toLeft.2 ha)) y
        (hL X' (mem_toLeft.2 hb)) (hrefl y)
    · exact absurd (mem_toRight.2 hb) (by rw [hR]; exact notMem_empty _)
  have hsing : term T w S (fun _ _ => 1) (fun _ _ => 1) Sm {Sum.inl Y} = S Y := by
    have h1 : ({Sum.inl Y} : Finset (Finset ι ⊕ Finset ι)).toLeft = {Y} := by ext Y; simp
    have h2 : ({Sum.inl Y} : Finset (Finset ι ⊕ Finset ι)).toRight = ∅ := by ext i; simp
    have h3 : Valid T ({Sum.inl Y} : Finset (Finset ι ⊕ Finset ι)) := by
      refine ⟨fun a ha b hb hne => ?_, fun W hW => ?_⟩
      · rw [h1, mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hne
      · rw [h2] at hW; exact absurd hW (notMem_empty _)
    have h4 : supp (Sum.elim id id) ({Sum.inl Y} : Finset (Finset ι ⊕ Finset ι)) = Y := by
      rw [supp, singleton_biUnion]; rfl
    have h5 : U ({Y} : Finset (Finset ι)) = Y := by rw [U, singleton_biUnion]; rfl
    rw [term, if_pos h3, h1, h2, h4, h5, sdiff_self, prod_singleton, prod_empty, mul_one, hKt]
    simp [wt]
  rw [extr, act]
  by_cases hY : Y ∈ polys Λ
  · rw [sum_eq_single_of_mem {Sum.inl Y}, hsing]
    · refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 (by simpa using hY)),
        conn_singleton _ _⟩, ?_⟩
      rw [supp, singleton_biUnion]; rfl
    · intro 𝒞 h𝒞 hne
      obtain ⟨h2, h3⟩ := mem_filter.1 h𝒞
      refine hterm 𝒞 (mem_filter.1 h2).2.1 fun Y' hY' => hne ?_
      rw [hY'] at h3 ⊢
      rw [supp, singleton_biUnion] at h3
      have : Y' = Y := h3
      rw [this]
  · rw [hS' Y hY]
    refine sum_eq_zero fun 𝒞 h𝒞 => ?_
    obtain ⟨h2, h3⟩ := mem_filter.1 h𝒞
    by_cases h4 : ∃ Y', 𝒞 = {Sum.inl Y'}
    · obtain ⟨Y', rfl⟩ := h4
      rw [supp, singleton_biUnion] at h3
      have h5 : Y' = Y := h3
      subst h5
      refine absurd ?_ hY
      have := mem_powerset.1 (mem_filter.1 h2).1 (mem_singleton_self _)
      simpa using this
    · push Not at h4
      exact hterm 𝒞 (mem_filter.1 h2).2.1 h4

/-- **主项**：位 `false` 时的一步。 -/
theorem Knew_main (hrefl : ∀ x, T x x) (h𝔼 : 𝔼 0 = 0) (hc : ∀ l, 0 < cst l) {y : ι}
    (φ : 𝔽) {Z : Finset ι} (hZ : Z ∈ polys (Λ.image q)) :
    Knew T q Λ Sm 𝔼 (v φ) (Kb y K (φ, false)) (Pb P (φ, false)) (fb f (φ, false)) (fb fi (φ, false))
      (vb q Λ v v'' cst (φ, false)) cst Z =
    (∏ l ∈ Z, cst l)⁻¹ * ∑ X ∈ (polys Λ).filter (fun X => y ∈ X ∧ X.image q = Z),
      𝔼 (K φ X) * wt (v φ) (units q Λ Z \ X) := by
  have hf1 : fb f (φ, false) = fun _ _ => (1 : ℝ) := by funext W l; simp [fb]
  have hf2 : fb fi (φ, false) = fun _ _ => (1 : ℝ) := by funext W l; simp [fb]
  have hS := 𝒮_single (T := T) (q := q) (Λ := Λ) (𝔼 := 𝔼) (v := v φ) (K := Kb y K (φ, false))
    (P := Pb P (φ, false)) hrefl h𝔼 (y := y) (fun X hX => by simp [Kb, hX]) (fun i => by simp [Pb])
  have hS1 : ∀ Y, q y ∉ Y → 𝒮 q T T Λ 𝔼 (v φ) (Kb y K (φ, false)) (Pb P (φ, false)) Y = 0 := by
    intro Y hY
    rw [hS]
    refine sum_eq_zero fun X hX => absurd ?_ hY
    obtain ⟨_, h2, h3⟩ := mem_filter.1 hX
    exact h3 ▸ mem_image_of_mem q h2
  have hS2 : ∀ Y ∉ polys (Λ.image q),
      𝒮 q T T Λ 𝔼 (v φ) (Kb y K (φ, false)) (Pb P (φ, false)) Y = 0 := by
    intro Y hY
    rw [hS]
    refine sum_eq_zero fun X hX => absurd ?_ hY
    obtain ⟨h1, _, h3⟩ := mem_filter.1 hX
    obtain ⟨h4, h5⟩ := mem_polys.1 h1
    exact mem_polys.2 ⟨h3 ▸ image_subset_image h4, h3 ▸ h5.image q⟩
  have hK2 : K₂ T q Λ Sm 𝔼 (v φ) (Kb y K (φ, false)) (Pb P (φ, false)) (fb f (φ, false))
      (fb fi (φ, false)) = 𝒮 q T T Λ 𝔼 (v φ) (Kb y K (φ, false)) (Pb P (φ, false)) := by
    funext Y
    rw [K₂, hf1, hf2]
    exact extr_single hrefl hS1 hS2 Y
  rw [Knew, hK2]
  congr 1
  rw [𝒮_single (T := T) (q := id) (Λ := Λ.image q) (𝔼 := id) hrefl rfl (y := q y) hS1
    (fun l => P₃_false hc φ l)]
  by_cases hyZ : q y ∈ Z
  · rw [sum_eq_single_of_mem Z]
    · have h1 : units id (Λ.image q) Z \ Z = ∅ := by
        refine sdiff_eq_empty_iff_subset.2 fun x hx => ?_
        exact (mem_filter.1 hx).2
      rw [h1, wt, prod_empty, mul_one]
      show 𝒮 q T T Λ 𝔼 (v φ) (Kb y K (φ, false)) (Pb P (φ, false)) Z = _
      rw [hS]
      refine sum_congr rfl fun X hX => ?_
      have h2 := (mem_filter.1 hX).2.1
      rw [Kb, if_pos h2]
    · exact mem_filter.2 ⟨hZ, hyZ, image_id⟩
    · intro Y hY hne
      have := (mem_filter.1 hY).2.2
      rw [image_id] at this
      exact absurd this hne
  · rw [sum_eq_zero, sum_eq_zero]
    · intro X hX
      obtain ⟨_, h2, h3⟩ := mem_filter.1 hX
      exact absurd (h3 ▸ mem_image_of_mem q h2) hyZ
    · intro Y hY
      obtain ⟨_, h2, h3⟩ := mem_filter.1 hY
      rw [image_id] at h3
      exact absurd (h3 ▸ h2) hyZ

/-- **余项的界**：`𝓛 k = 𝓛⁰ k + O(kNew / τ)`。 -/
theorem bd_rest (hN : NormSys Bd) (hτ : 0 < τ) (hrefl : ∀ x, T x x)
    (h : Est Bd T q Λ Fz Um Sm 𝔼 v K P f fi v'' cst C p ρ k) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hρ : 0 ≤ ρ) (hk : ∀ X, 0 ≤ k X) (h𝔼 : 𝔼 0 = 0) (y : ι) {Z : Finset ι}
    (hZ : Z ∈ polys (Λ.image q)) :
    Bd Z (fun φ => Knew T q Λ Sm 𝔼 (v φ) (K φ) (P φ) (f φ) (fi φ) (v'' φ) cst Z -
      (∏ l ∈ Z, cst l)⁻¹ * ∑ X ∈ (polys Λ).filter (fun X => y ∈ X ∧ X.image q = Z),
        𝔼 (K φ X) * wt (v φ) (units q Λ Z \ X))
      (kNew T q Λ Fz Um Sm C ((1 + τ) * p) ((1 + τ) * ρ) (kb' y τ k) Z / τ) := by
  have h1 := bd_Knew (pairNormSys hN hτ.le) hrefl (pairEst hN hτ.le h hC hp hρ hk h𝔼 y) hC
    (by positivity) (by positivity)
    (fun X => by unfold kb'; split_ifs; exacts [hk X, mul_nonneg (by positivity) (hk X)])
    (mem_polys.1 hZ).1 h𝔼
  obtain ⟨m, d, h2, h3, h4, h5, h6, h7⟩ := h1
  have h8 : d ≤ kNew T q Λ Fz Um Sm C ((1 + τ) * p) ((1 + τ) * ρ) (kb' y τ k) Z / τ := by
    rw [le_div_iff₀ hτ]; linarith
  refine hN.mono ?_ h8
  have h9 : ∀ φ, Knew T q Λ Sm 𝔼 (v φ) (Kb y K (φ, true)) (Pb P (φ, true)) (fb f (φ, true))
      (fb fi (φ, true)) (vb q Λ v v'' cst (φ, true)) cst Z =
      Knew T q Λ Sm 𝔼 (v φ) (K φ) (P φ) (f φ) (fi φ) (v'' φ) cst Z := by
    intro φ
    have e1 : Kb y K (φ, true) = K φ := by funext X; simp [Kb]
    have e2 : Pb P (φ, true) = P φ := by funext X; simp [Pb]
    have e3 : fb f (φ, true) = f φ := by funext W l; simp [fb]
    have e4 : fb fi (φ, true) = fi φ := by funext W l; simp [fb]
    have e5 : vb q Λ v v'' cst (φ, true) = v'' φ := by funext l; simp [vb]
    rw [e1, e2, e3, e4, e5]
  simp only [h9, Knew_main hrefl h𝔼 h.cst_pos _ hZ] at h7
  exact h7

end

end Ins

end ConformalPhi4
