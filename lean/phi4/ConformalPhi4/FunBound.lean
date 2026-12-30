/-
可变尺度的一步重整化群：估计（命题 15.5 证明中的 (iv)，引理 15.6）。

`NormSys` 是活动度范数的抽象性质：`Bd X a A` 读作“泛函 `a` 只依赖 `X` 上的场，范数 `≤ A`”（范数含调节子，
场在冻结块上限于正则的）。这些性质对 [2] 的范数是初等的（不相交聚合物上的次可乘性、三角不等式）。

`Est` 是一步中单项的界，是分析输入的全部：
  * `fluct`：涨落积分的一项（来自附录 B 的 B1 与 B3，加 Jensen 不等式）；
  * `extr⁺`、`extr⁻`、`bdry`：抽取因子（来自 B11 的 Cauchy 估计）；
  * `cst`：真空能因子。
结论 `bd_Knew`：一步之后的活动度的范数不超过 `Step.kNew`。
-/
import ConformalPhi4.FunStep

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Step

open Polymer Cluster Extraction Reblock ActBound

open Classical in
section

variable {ι 𝔽 R : Type*} [CommRing R]

/-- 活动度范数的抽象性质。 -/
structure NormSys (Bd : Finset ι → (𝔽 → ℝ) → ℝ → Prop) : Prop where
  zero : ∀ X, Bd X 0 0
  one : Bd ∅ 1 1
  add : ∀ {X a b A B}, Bd X a A → Bd X b B → Bd X (a + b) (A + B)
  smul : ∀ {X a A} (c : ℝ), Bd X a A → Bd X (fun φ => c * a φ) (|c| * A)
  mono : ∀ {X a A B}, Bd X a A → A ≤ B → Bd X a B
  mul : ∀ {X Y a b A B}, Disjoint X Y → Bd X a A → Bd Y b B → Bd (X ∪ Y) (a * b) (A * B)

variable {Bd : Finset ι → (𝔽 → ℝ) → ℝ → Prop}

lemma NormSys.nonneg_bd (h : NormSys Bd) (X : Finset ι) {A : ℝ} (hA : 0 ≤ A) : Bd X 0 A :=
  h.mono (h.zero X) hA

lemma NormSys.sum (h : NormSys Bd) {β : Type*} (s : Finset β) {X : Finset ι} {a : β → 𝔽 → ℝ}
    {A : β → ℝ} (hb : ∀ i ∈ s, Bd X (a i) (A i)) : Bd X (fun φ => ∑ i ∈ s, a i φ) (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact h.zero X
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact h.add (hb i (mem_insert_self _ _)) (ih fun j hj => hb j (mem_insert_of_mem hj))

lemma NormSys.sub (h : NormSys Bd) {X : Finset ι} {a b : 𝔽 → ℝ} {A B : ℝ} (ha : Bd X a A)
    (hb : Bd X b B) : Bd X (fun φ => a φ - b φ) (A + B) := by
  have h1 := h.smul (-1) hb
  rw [abs_neg, abs_one, one_mul] at h1
  have h2 := h.add ha h1
  have h3 : (a + fun φ => -1 * b φ) = fun φ => a φ - b φ := by funext φ; simp [sub_eq_add_neg]
  rwa [h3] at h2

/-- 互不接触的聚合物族上的乘积。 -/
lemma NormSys.prod (h : NormSys Bd) {T : ι → ι → Prop} (hrefl : ∀ x, T x x)
    {A : Finset ι → 𝔽 → ℝ} {k : Finset ι → ℝ} (𝒴 : Finset (Finset ι)) (hap : PW (Apart T) id 𝒴)
    (hb : ∀ Y ∈ 𝒴, Bd Y (A Y) (k Y)) : Bd (U 𝒴) (fun φ => ∏ Y ∈ 𝒴, A Y φ) (∏ Y ∈ 𝒴, k Y) := by
  induction 𝒴 using Finset.induction_on with
  | empty => simp only [prod_empty]; exact h.one
  | insert Y 𝒴 hY ih =>
    simp only [prod_insert hY]
    have h1 : U (insert Y 𝒴) = Y ∪ U 𝒴 := by simp [U]
    rw [h1]
    refine h.mul (disjoint_left.2 fun x hx hx' => ?_) (hb Y (mem_insert_self _ _))
      (ih (fun Z hZ Z' hZ' => hap Z (mem_insert_of_mem hZ) Z' (mem_insert_of_mem hZ'))
        fun Z hZ => hb Z (mem_insert_of_mem hZ))
    obtain ⟨Z, hZ, hxZ⟩ := mem_U.1 hx'
    exact hap Y (mem_insert_self _ _) Z (mem_insert_of_mem hZ) (fun he => hY (he ▸ hZ)) x hx x hxZ
      (hrefl x)

/-- 对归并活动度求和。 -/
lemma NormSys.act (h : NormSys Bd) {α : Type*} [DecidableEq α] {T : ι → ι → Prop}
    {s : α → Finset ι} {S : Finset α} {V : Finset α → Prop} {Φ : 𝔽 → Finset α → ℝ} {w : α → ℝ}
    (h0 : ∀ 𝒞 ⊆ S, ¬ V 𝒞 → ∀ φ, Φ φ 𝒞 = 0)
    (h1 : ∀ 𝒞 ⊆ S, V 𝒞 → 𝒞.Nonempty → Bd (supp s 𝒞) (fun φ => Φ φ 𝒞) (∏ a ∈ 𝒞, w a))
    (Z : Finset ι) : Bd Z (fun φ => act T s S (Φ φ) Z) (nact T s S V w Z) := by
  refine h.sum _ fun 𝒞 h𝒞 => ?_
  obtain ⟨h2, h3⟩ := mem_filter.1 h𝒞
  obtain ⟨h4, h5⟩ := mem_filter.1 h2
  have h6 := mem_powerset.1 h4
  by_cases hV : V 𝒞
  · rw [if_pos hV, ← h3]; exact h1 𝒞 h6 hV h5.1
  · rw [if_neg hV]
    have : (fun φ => Φ φ 𝒞) = 0 := funext fun φ => h0 𝒞 h6 hV φ
    rw [this]; exact h.zero Z

/-- **一步中单项的界。** `v, K, P, f, fi, v''` 都是粗场 `φ` 的函数（`K, P` 还依赖涨落场）。 -/
structure Est (Bd : Finset ι → (𝔽 → ℝ) → ℝ → Prop) (T : ι → ι → Prop) (q : ι → ι)
    (Λ Fz Um : Finset ι) (Sm : Finset (Finset ι)) (𝔼 : R → ℝ) (v : 𝔽 → ι → ℝ)
    (K : 𝔽 → Finset ι → R) (P : 𝔽 → ι → R) (f fi : 𝔽 → Finset ι → ι → ℝ) (v'' : 𝔽 → ι → ℝ)
    (cst : ι → ℝ) (C p ρ : ℝ) (k : Finset ι → ℝ) : Prop where
  fluct : ∀ 𝒞 ⊆ (polys Λ).disjSum Λ, V₁ T Um 𝒞 → 𝒞.Nonempty →
    Bd (supp (cl q) 𝒞) (fun φ => wgt q T Λ 𝔼 (v φ) (K φ) (P φ) 𝒞) (∏ a ∈ 𝒞, w1 Fz Um C p k a)
  noP : ∀ φ, ∀ i ∈ Λ, i ∉ Um → P φ i = 0
  extrPos : ∀ 𝒲 ⊆ Sm, 𝒲.Nonempty → Bd (U 𝒲)
    (fun φ => wt (vL q Λ (v φ)) (U 𝒲) * ∏ W ∈ 𝒲, (wt (f φ W) W - 1)) (ρ ^ 𝒲.card)
  extrNeg : ∀ 𝒲 ⊆ Sm, 𝒲.Nonempty → ∀ A ⊆ U 𝒲, Bd A
    (fun φ => wt (newW (vL q Λ (v φ)) (f φ) Sm) A * ∏ W ∈ 𝒲, (wt (fi φ W) (W ∩ A) - 1))
    (ρ ^ 𝒲.card)
  bdry : ∀ l ∈ Um.image q, Bd {l} (fun φ => P₃ q Λ Sm (v φ) (f φ) (v'' φ) cst l) ρ
  noBdry : ∀ φ, ∀ l ∈ Λ.image q, l ∉ Um.image q →
    P₃ q Λ Sm (v φ) (f φ) (v'' φ) cst l = 0
  cst_pos : ∀ l, 0 < cst l
  cst_ge : ∀ l ∈ Um.image q, 1 / 2 ≤ cst l
  cst_one : ∀ l ∈ Λ.image q, l ∉ Um.image q → cst l = 1

variable {T : ι → ι → Prop} {q : ι → ι} {Λ Fz Um : Finset ι} {D : ℝ} {Sm : Finset (Finset ι)}
  {𝔼 : R → ℝ} {v : 𝔽 → ι → ℝ} {K : 𝔽 → Finset ι → R} {P : 𝔽 → ι → R}
  {f fi : 𝔽 → Finset ι → ι → ℝ} {v'' : 𝔽 → ι → ℝ} {cst : ι → ℝ} {C p ρ : ℝ} {k : Finset ι → ℝ}

/-- 对象族的支集是占据的块与小集之并。 -/
lemma supp_sdiff_subset (𝒞 : Finset (Finset ι ⊕ Finset ι)) :
    supp (Sum.elim id id) 𝒞 \ U 𝒞.toLeft ⊆ U 𝒞.toRight := by
  intro x hx
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
  obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 h1
  rcases a with Y | W
  · exact absurd (mem_U.2 ⟨Y, mem_toLeft.2 ha, hxa⟩) h2
  · exact mem_U.2 ⟨W, mem_toRight.2 ha, hxa⟩

lemma supp_eq (𝒞 : Finset (Finset ι ⊕ Finset ι)) :
    supp (Sum.elim id id) 𝒞 = U 𝒞.toLeft ∪ (supp (Sum.elim id id) 𝒞 \ U 𝒞.toLeft) := by
  refine (union_sdiff_of_subset fun x hx => ?_).symm
  obtain ⟨Y, hY, hxY⟩ := mem_U.1 hx
  exact mem_biUnion.2 ⟨_, mem_toLeft.1 hY, hxY⟩

lemma prod_sum_elim {α β : Type*} [DecidableEq α] [DecidableEq β] (𝒞 : Finset (α ⊕ β))
    (g : α → ℝ) (g' : β → ℝ) :
    ∏ a ∈ 𝒞, Sum.elim g g' a = (∏ a ∈ 𝒞.toLeft, g a) * ∏ b ∈ 𝒞.toRight, g' b := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := 𝒞)]
  rw [prod_disjSum]; rfl

lemma s1_nonneg (hC : 0 ≤ C) (hp : 0 ≤ p) (hk : ∀ X, 0 ≤ k X) (Z : Finset ι) :
    0 ≤ s1 T q Λ Fz Um C p k Z := by
  refine nact_nonneg ?_ Z
  rintro (X | i)
  · exact mul_nonneg (pow_nonneg hC _) (hk X)
  · simp only [w1, Sum.elim_inr]; split_ifs <;> positivity

lemma s2_nonneg (hC : 0 ≤ C) (hp : 0 ≤ p) (hρ : 0 ≤ ρ) (hk : ∀ X, 0 ≤ k X) (Z : Finset ι) :
    0 ≤ s2 T q Λ Fz Um Sm C p ρ k Z := by
  refine nact_nonneg ?_ Z
  rintro (Y | W)
  · exact add_nonneg (s1_nonneg hC hp hk Y) (nact_nonneg (fun _ => hρ) Y)
  · exact hρ

lemma s3_nonneg (hC : 0 ≤ C) (hp : 0 ≤ p) (hρ : 0 ≤ ρ) (hk : ∀ X, 0 ≤ k X) (Z : Finset ι) :
    0 ≤ s3 T q Λ Fz Um Sm C p ρ k Z := by
  refine nact_nonneg ?_ Z
  rintro (Y | l)
  · exact s2_nonneg hC hp hρ hk Y
  · simp only [Sum.elim_inr]; split_ifs
    · exact hρ
    · exact le_rfl

lemma kNew_nonneg (hC : 0 ≤ C) (hp : 0 ≤ p) (hρ : 0 ≤ ρ) (hk : ∀ X, 0 ≤ k X) (Z : Finset ι) :
    0 ≤ kNew T q Λ Fz Um Sm C p ρ k Z :=
  mul_nonneg (by positivity) (s3_nonneg hC hp hρ hk Z)

/-- 三个归并的界合起来。 -/
theorem bd_Knew (hN : NormSys Bd) (hrefl : ∀ x, T x x)
    (h : Est Bd T q Λ Fz Um Sm 𝔼 v K P f fi v'' cst C p ρ k) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hρ : 0 ≤ ρ) (hk : ∀ X, 0 ≤ k X) {Z : Finset ι} (hZ : Z ⊆ Λ.image q)
    (h𝔼 : 𝔼 0 = 0) :
    Bd Z (fun φ => Knew T q Λ Sm 𝔼 (v φ) (K φ) (P φ) (f φ) (fi φ) (v'' φ) cst Z)
      (kNew T q Λ Fz Um Sm C p ρ k Z) := by
  -- `𝒮`
  have hS1 : ∀ Y, Bd Y (fun φ => 𝒮 q T T Λ 𝔼 (v φ) (K φ) (P φ) Y) (s1 T q Λ Fz Um C p k Y) := by
    refine hN.act (fun 𝒞 h𝒞 hV φ => ?_) h.fluct
    by_cases hok : Ok T 𝒞
    · have : ¬ 𝒞.toRight ⊆ Um := fun h1 => hV ⟨hok, h1⟩
      obtain ⟨i, hi, hiU⟩ := not_subset.1 this
      have hiΛ : i ∈ Λ := by
        rcases mem_disjSum.1 (h𝒞 (mem_toRight.1 hi)) with ⟨Y, _, he⟩ | ⟨j, hj, he⟩
        · exact absurd he (by simp)
        · exact Sum.inr.inj he ▸ hj
      rw [wgt, if_pos hok, prod_eq_zero hi (h.noP φ i hiΛ hiU), mul_zero, h𝔼, zero_mul]
    · rw [wgt, if_neg hok]
  -- `e^{-V} (e^F - 1)^+`
  have hJ : ∀ Y, Bd Y (fun φ => wt (vL q Λ (v φ)) Y * Jp T (f φ) Sm Y) (jn T Sm ρ Y) := by
    intro Y
    have h1 : (fun φ => wt (vL q Λ (v φ)) Y * Jp T (f φ) Sm Y) = fun φ => act T id Sm
        (fun 𝒲 => wt (vL q Λ (v φ)) (supp id 𝒲) * ∏ W ∈ 𝒲, (wt (f φ W) W - 1)) Y := by
      funext φ
      rw [Jp, act, act, mul_sum]
      refine sum_congr rfl fun 𝒲 h𝒲 => ?_
      rw [(mem_filter.1 h𝒲).2]
    rw [h1]
    refine hN.act (V := fun _ => True) (fun _ _ hV => absurd trivial hV) (fun 𝒲 h𝒲 _ hne => ?_) Y
    rw [prod_const]
    exact h.extrPos 𝒲 h𝒲 hne
  have hKt : ∀ Y, Bd Y (fun φ => Kt T (vL q Λ (v φ)) (𝒮 q T T Λ 𝔼 (v φ) (K φ) (P φ)) (f φ) Sm Y)
      (s1 T q Λ Fz Um C p k Y + jn T Sm ρ Y) := fun Y => hN.sub (hS1 Y) (hJ Y)
  -- 抽取
  have hS2 : ∀ Y, Bd Y (fun φ => K₂ T q Λ Sm 𝔼 (v φ) (K φ) (P φ) (f φ) (fi φ) Y)
      (s2 T q Λ Fz Um Sm C p ρ k Y) := by
    refine hN.act (fun 𝒞 _ hV φ => by rw [term, if_neg hV]) fun 𝒞 h𝒞 hV _ => ?_
    have hRS : 𝒞.toRight ⊆ Sm := fun W hW => by
      rcases mem_disjSum.1 (h𝒞 (mem_toRight.1 hW)) with ⟨Y, _, he⟩ | ⟨W', hW', he⟩
      · exact absurd he (by simp)
      · exact Sum.inr.inj he ▸ hW'
    set A := supp (Sum.elim id id) 𝒞 \ U 𝒞.toLeft with hA
    have h2 : (fun φ => term T (vL q Λ (v φ)) (𝒮 q T T Λ 𝔼 (v φ) (K φ) (P φ)) (f φ) (fi φ) Sm 𝒞) =
        (fun φ => ∏ Y ∈ 𝒞.toLeft, Kt T (vL q Λ (v φ)) (𝒮 q T T Λ 𝔼 (v φ) (K φ) (P φ)) (f φ) Sm Y) *
          fun φ => wt (newW (vL q Λ (v φ)) (f φ) Sm) A *
            ∏ W ∈ 𝒞.toRight, (wt (fi φ W) (W ∩ A) - 1) := by
      funext φ
      rw [term, if_pos hV, Pi.mul_apply]
      have h3 : ∀ W ∈ 𝒞.toRight, W \ U 𝒞.toLeft = W ∩ A := fun W hW => by
        ext x
        simp only [hA, mem_sdiff, mem_inter]
        exact ⟨fun h4 => ⟨h4.1, mem_biUnion.2 ⟨_, mem_toRight.1 hW, h4.1⟩, h4.2⟩,
          fun h4 => ⟨h4.1, h4.2.2⟩⟩
      have h4 : ∏ W ∈ 𝒞.toRight, (wt (fi φ W) (W \ U 𝒞.toLeft) - 1) =
          ∏ W ∈ 𝒞.toRight, (wt (fi φ W) (W ∩ A) - 1) :=
        prod_congr rfl fun W hW => by rw [h3 W hW]
      rw [h4]
      ring
    rw [h2, prod_sum_elim, prod_const, supp_eq 𝒞]
    refine hN.mul disjoint_sdiff (hN.prod hrefl _ hV.1 fun Y _ => hKt Y) ?_
    rw [← hA]
    rcases 𝒞.toRight.eq_empty_or_nonempty with he | hne
    · have hA0 : A = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨W, hW, _⟩ := mem_U.1 (supp_sdiff_subset 𝒞 hx)
        rw [he] at hW; exact notMem_empty _ hW
      rw [he, hA0]
      have : (fun φ => wt (newW (vL q Λ (v φ)) (f φ) Sm) ∅ *
          ∏ W ∈ (∅ : Finset (Finset ι)), (wt (fi φ W) (W ∩ ∅) - 1)) = (1 : 𝔽 → ℝ) := by
        funext φ; simp [wt]
      rw [this, card_empty, pow_zero]
      exact hN.one
    · exact h.extrNeg _ hRS hne A (supp_sdiff_subset 𝒞)
  -- 边界修正
  have hS3 : Bd Z (fun φ => 𝒮 id T T (Λ.image q) id (fun l => cst l * v'' φ l)
      (K₂ T q Λ Sm 𝔼 (v φ) (K φ) (P φ) (f φ) (fi φ)) (P₃ q Λ Sm (v φ) (f φ) (v'' φ) cst) Z)
      (s3 T q Λ Fz Um Sm C p ρ k Z) := by
    refine hN.act (fun 𝒞 h𝒞 hV φ => ?_) (fun 𝒞 h𝒞 hV _ => ?_) Z
    · by_cases hok : Ok T 𝒞
      · have : ¬ 𝒞.toRight ⊆ Um.image q := fun h1 => hV ⟨hok, h1⟩
        obtain ⟨i, hi, hiU⟩ := not_subset.1 this
        have hiΛ : i ∈ Λ.image q := by
          rcases mem_disjSum.1 (h𝒞 (mem_toRight.1 hi)) with ⟨Y, _, he⟩ | ⟨j, hj, he⟩
          · exact absurd he (by simp)
          · exact Sum.inr.inj he ▸ hj
        rw [wgt, if_pos hok, prod_eq_zero hi (h.noBdry φ i hiΛ hiU), mul_zero]
        exact zero_mul _
      · rw [wgt, if_neg hok]
    · obtain ⟨hok, hR⟩ := hV
      have h2 : supp (cl id) 𝒞 = occ 𝒞 := by
        ext x
        constructor
        · intro hx
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 hx
          rcases a with Y | i
          · exact mem_union_left _ (mem_U.2 ⟨Y, mem_toLeft.2 ha, by simpa [cl] using hxa⟩)
          · have : x = i := by simpa [cl] using hxa
            exact mem_union_right _ (this ▸ mem_toRight.2 ha)
        · exact fun hx => mem_supp_cl (q := id) hx
      have h3 : (fun φ => wgt id T (Λ.image q) id (fun l => cst l * v'' φ l)
          (K₂ T q Λ Sm 𝔼 (v φ) (K φ) (P φ) (f φ) (fi φ)) (P₃ q Λ Sm (v φ) (f φ) (v'' φ) cst) 𝒞) =
          (fun φ => ∏ X ∈ 𝒞.toLeft, K₂ T q Λ Sm 𝔼 (v φ) (K φ) (P φ) (f φ) (fi φ) X) *
            fun φ => ∏ i ∈ 𝒞.toRight, P₃ q Λ Sm (v φ) (f φ) (v'' φ) cst i := by
        funext φ
        have h4 : units id (Λ.image q) (supp (cl id) 𝒞) \ occ 𝒞 = ∅ := by
          rw [h2]
          exact sdiff_eq_empty_iff_subset.2 fun x hx => (mem_filter.1 hx).2
        rw [wgt, if_pos hok, h4, wt, prod_empty, mul_one]
        rfl
      rw [h3, prod_sum_elim, h2, occ]
      refine hN.mul hok.2.symm (hN.prod hrefl _ hok.1 fun Y _ => hS2 Y) ?_
      -- 单块因子的乘积
      have h5 : ∀ 𝒟 ⊆ Um.image q, Bd 𝒟 (fun φ => ∏ i ∈ 𝒟, P₃ q Λ Sm (v φ) (f φ) (v'' φ) cst i)
          (∏ i ∈ 𝒟, if i ∈ Um.image q then ρ else 0) := by
        intro 𝒟
        induction 𝒟 using Finset.induction_on with
        | empty => intro _; simp only [prod_empty]; exact hN.one
        | insert i 𝒟 hi ih =>
          intro h𝒟
          simp only [prod_insert hi]
          rw [insert_eq, if_pos (h𝒟 (mem_insert_self _ _))]
          exact hN.mul (disjoint_singleton_left.2 hi) (h.bdry i (h𝒟 (mem_insert_self _ _)))
            (ih ((subset_insert _ _).trans h𝒟))
      exact h5 _ hR
  -- 真空能
  refine hN.mono (hN.smul _ hS3) ?_
  refine mul_le_mul_of_nonneg_right ?_ (s3_nonneg hC hp hρ hk Z)
  have h1 : 0 < ∏ l ∈ Z, cst l := prod_pos fun l _ => h.cst_pos l
  rw [abs_of_pos (inv_pos.2 h1)]
  refine inv_le_of_inv_le₀ (by positivity) ?_
  have h2 : ∏ l ∈ Z, cst l = (∏ l ∈ Z \ Um.image q, cst l) * ∏ l ∈ Z ∩ Um.image q, cst l := by
    rw [← prod_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have h3 : ∏ l ∈ Z \ Um.image q, cst l = 1 := prod_eq_one fun l hl =>
    h.cst_one l (hZ (mem_sdiff.1 hl).1) (mem_sdiff.1 hl).2
  rw [h2, h3, one_mul, ← inv_pow, ← prod_const]
  exact prod_le_prod (fun _ _ => by norm_num) fun l hl => by
    have := h.cst_ge l (mem_inter.1 hl).2; linarith

end

end Step

end ConformalPhi4
