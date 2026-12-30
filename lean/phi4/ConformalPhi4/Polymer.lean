/-
第 9.1 节的聚合物代数（有限环面，纯组合，不用 [2]）。

  * `gas`：`𝒵(𝕋 ∖ X)`，互不接触、且不接触 `X` 的聚合物族之和；
  * `ins`：局部活动度的泛函 `ℱ[𝗄] = ∑_X 𝗄(X) 𝒵(𝕋 ∖ X)`；
  * `unit`：单位活动度 `𝟙^B`；`ins_unit`：`ℱ[𝟙^B] = 𝒵`；
  * `ins_unit_region`：带另一处插入时的版本（引理 9.5(b) 的第一式）。

块的集合是有限类型 `ι`；`T x y` 表示两个闭块相交（自反、对称）。`w i = e^{-V(Δ_i)}`。
这里的恒等式不需要聚合物连通，所以没有写进定义。
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Polymer

open Classical in
section

variable {ι R : Type*}

/-- 作为闭集不相交。 -/
def Apart (T : ι → ι → Prop) (X Y : Finset ι) : Prop := ∀ x ∈ X, ∀ y ∈ Y, ¬ T x y

/-- 互不接触的非空聚合物族。 -/
def Fam (T : ι → ι → Prop) (𝒴 : Finset (Finset ι)) : Prop :=
  (∀ Y ∈ 𝒴, Y.Nonempty) ∧ ∀ Y ∈ 𝒴, ∀ Y' ∈ 𝒴, Y ≠ Y' → Apart T Y Y'

/-- 一族聚合物的并。 -/
noncomputable def U (𝒴 : Finset (Finset ι)) : Finset ι := 𝒴.biUnion id

lemma mem_U {𝒴 : Finset (Finset ι)} {i : ι} : i ∈ U 𝒴 ↔ ∃ Y ∈ 𝒴, i ∈ Y := by
  simp [U]

lemma U_union (𝒜 ℬ : Finset (Finset ι)) : U (𝒜 ∪ ℬ) = U 𝒜 ∪ U ℬ := by
  ext i; simp only [mem_U, mem_union]
  constructor
  · rintro ⟨Y, hY | hY, hi⟩
    · exact Or.inl ⟨Y, hY, hi⟩
    · exact Or.inr ⟨Y, hY, hi⟩
  · rintro (⟨Y, hY, hi⟩ | ⟨Y, hY, hi⟩)
    · exact ⟨Y, Or.inl hY, hi⟩
    · exact ⟨Y, Or.inr hY, hi⟩

variable [Fintype ι] [CommRing R]

/-- `𝒵(𝕋 ∖ X)`。 -/
noncomputable def gas (T : ι → ι → Prop) (w : ι → R) (K : Finset ι → R) (X : Finset ι) : R :=
  ∑ 𝒴 ∈ univ.filter fun 𝒴 => Fam T 𝒴 ∧ ∀ Y ∈ 𝒴, Apart T X Y,
    (∏ i ∈ (X ∪ U 𝒴)ᶜ, w i) * ∏ Y ∈ 𝒴, K Y

/-- `ℱ[𝗄]`。 -/
noncomputable def ins (T : ι → ι → Prop) (w : ι → R) (K k : Finset ι → R) : R :=
  ∑ X, k X * gas T w K X

/-- 与 `B` 接触、而不接触 `X₂` 的族。`X₂ = ∅` 时就是 `𝟙^B` 定义中的族。 -/
noncomputable def famAt (T : ι → ι → Prop) (B X₂ : Finset ι) : Finset (Finset (Finset ι)) :=
  univ.filter fun 𝒜 => Fam T 𝒜 ∧ (∀ Y ∈ 𝒜, ¬ Apart T B Y) ∧ ∀ Y ∈ 𝒜, Apart T X₂ Y

/-- 单位活动度 `𝟙^B(X) = ∑ e^{-V(B ∖ ⋃Xᵢ)} ∏ K(Xᵢ)`，`Xᵢ` 都与 `B` 接触，`B ∪ ⋃Xᵢ = X`；
`X₂` 是另一处插入占据的区域。 -/
noncomputable def unit (T : ι → ι → Prop) (w : ι → R) (K : Finset ι → R) (B X₂ X : Finset ι) : R :=
  ∑ 𝒜 ∈ (famAt T B X₂).filter fun 𝒜 => B ∪ U 𝒜 = X, (∏ i ∈ B \ U 𝒜, w i) * ∏ Y ∈ 𝒜, K Y

variable {T : ι → ι → Prop} {w : ι → R} {K : Finset ι → R}

/-- **归并**：在挖去 `X₂` 的区域里，把与 `B` 接触的聚合物归到一起。`X₂ = ∅` 时是
`ℱ[𝟙^B] = 𝒵`；一般的 `X₂`（不接触 `B`）是引理 9.5(b) 的第一式。 -/
theorem ins_unit_region (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) {B X₂ : Finset ι}
    (hB : Apart T X₂ B) :
    ∑ X, unit T w K B X₂ X * gas T w K (X₂ ∪ X) = gas T w K X₂ := by
  have hap : ∀ {X Y : Finset ι}, Apart T X Y → Apart T Y X := fun h y hy x hx ht =>
    h x hx y hy (hsymm _ _ ht)
  have hdisj : ∀ {X Y : Finset ι}, Apart T X Y → Disjoint X Y := fun h =>
    disjoint_left.2 fun x hx hy => h x hx x hy (hrefl x)
  -- 左边写成对 `(𝒜, ℬ)` 的和
  have h1 : ∑ X, unit T w K B X₂ X * gas T w K (X₂ ∪ X) =
      ∑ 𝒜 ∈ famAt T B X₂, ((∏ i ∈ B \ U 𝒜, w i) * ∏ Y ∈ 𝒜, K Y) *
        gas T w K (X₂ ∪ (B ∪ U 𝒜)) := by
    rw [← sum_fiberwise (famAt T B X₂) (fun 𝒜 => B ∪ U 𝒜)]
    refine sum_congr rfl fun X _ => ?_
    rw [unit, sum_mul]
    refine sum_congr rfl fun 𝒜 h𝒜 => ?_
    rw [(mem_filter.1 h𝒜).2]
  rw [h1]
  simp only [gas, mul_sum]
  rw [sum_sigma']
  refine sum_nbij' (fun p => p.1 ∪ p.2)
    (fun 𝒴 => ⟨𝒴.filter fun Y => ¬ Apart T B Y, 𝒴.filter fun Y => Apart T B Y⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨𝒜, ℬ⟩ hp
    simp only [mem_sigma, famAt, mem_filter, mem_univ, true_and] at hp ⊢
    obtain ⟨⟨h𝒜, hAB, hA2⟩, hℬ, hBX⟩ := hp
    have hcross : ∀ Y ∈ 𝒜, ∀ Y' ∈ ℬ, Apart T Y Y' := fun Y hY Y' hY' x hx y hy =>
      hBX Y' hY' x (mem_union_right _ (mem_union_right _ (mem_U.2 ⟨Y, hY, hx⟩))) y hy
    refine ⟨⟨fun Y hY => ?_, fun Y hY Y' hY' hne => ?_⟩, fun Y hY => ?_⟩
    · rcases mem_union.1 hY with h | h
      · exact h𝒜.1 Y h
      · exact hℬ.1 Y h
    · rcases mem_union.1 hY with h | h <;> rcases mem_union.1 hY' with h' | h'
      · exact h𝒜.2 Y h Y' h' hne
      · exact hcross Y h Y' h'
      · exact hap (hcross Y' h' Y h)
      · exact hℬ.2 Y h Y' h' hne
    · rcases mem_union.1 hY with h | h
      · exact hA2 Y h
      · exact fun x hx y hy => hBX Y h x (mem_union_left _ hx) y hy
  · intro 𝒴 h𝒴
    simp only [mem_sigma, famAt, mem_filter, mem_univ, true_and] at h𝒴 ⊢
    obtain ⟨⟨hne, hpair⟩, h2⟩ := h𝒴
    refine ⟨⟨⟨fun Y hY => hne Y (mem_filter.1 hY).1,
        fun Y hY Y' hY' h => hpair Y (mem_filter.1 hY).1 Y' (mem_filter.1 hY').1 h⟩,
      fun Y hY => hY.2, fun Y hY => h2 Y hY.1⟩,
      ⟨fun Y hY => hne Y (mem_filter.1 hY).1,
        fun Y hY Y' hY' h => hpair Y (mem_filter.1 hY).1 Y' (mem_filter.1 hY').1 h⟩, ?_⟩
    rintro Y ⟨hY, hBY⟩ x hx y hy
    rcases mem_union.1 hx with h | h
    · exact h2 Y hY x h y hy
    · rcases mem_union.1 h with h | h
      · exact hBY x h y hy
      · obtain ⟨Y', hY', hxY'⟩ := mem_U.1 h
        obtain ⟨hY'1, hY'2⟩ := mem_filter.1 hY'
        have hneq : Y' ≠ Y := fun he => hY'2 (he ▸ hBY)
        exact hpair Y' hY'1 Y hY hneq x hxY' y hy
  · rintro ⟨𝒜, ℬ⟩ hp
    simp only [mem_sigma, famAt, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨-, hAB, -⟩, -, hBX⟩ := hp
    have hℬB : ∀ Y ∈ ℬ, Apart T B Y := fun Y hY x hx y hy =>
      hBX Y hY x (mem_union_right _ (mem_union_left _ hx)) y hy
    simp only [Sigma.mk.injEq, heq_eq_eq]
    constructor
    · ext Y
      simp only [mem_filter, mem_union]
      exact ⟨fun ⟨h, h'⟩ => h.resolve_right fun hb => h' (hℬB Y hb), fun h => ⟨Or.inl h, hAB Y h⟩⟩
    · ext Y
      simp only [mem_filter, mem_union]
      exact ⟨fun ⟨h, h'⟩ => h.resolve_left fun ha => hAB Y ha h', fun h => ⟨Or.inr h, hℬB Y h⟩⟩
  · intro 𝒴 _
    ext Y
    simp only [mem_union, mem_filter]
    tauto
  · rintro ⟨𝒜, ℬ⟩ hp
    simp only [mem_sigma, famAt, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨h𝒜, hAB, hA2⟩, hℬ, hBX⟩ := hp
    have hℬB : ∀ Y ∈ ℬ, Apart T B Y := fun Y hY x hx y hy =>
      hBX Y hY x (mem_union_right _ (mem_union_left _ hx)) y hy
    have hd : Disjoint 𝒜 ℬ := disjoint_left.2 fun Y ha hb => hAB Y ha (hℬB Y hb)
    have hset : (X₂ ∪ U (𝒜 ∪ ℬ))ᶜ = (B \ U 𝒜) ∪ (X₂ ∪ (B ∪ U 𝒜) ∪ U ℬ)ᶜ := by
      ext i
      have hi1 : i ∈ B → i ∉ X₂ := fun h h' => disjoint_left.1 (hdisj hB) h' h
      have hi2 : i ∈ B → i ∉ U ℬ := fun h h' => by
        obtain ⟨Y, hY, hiY⟩ := mem_U.1 h'
        exact disjoint_left.1 (hdisj (hℬB Y hY)) h hiY
      simp only [U_union, mem_compl, mem_union, mem_sdiff]
      tauto
    have hdd : Disjoint (B \ U 𝒜) (X₂ ∪ (B ∪ U 𝒜) ∪ U ℬ)ᶜ := by
      refine disjoint_left.2 fun i hi hi' => ?_
      simp only [mem_sdiff, mem_compl, mem_union] at hi hi'
      tauto
    rw [hset, prod_union hdd, prod_union hd]
    ring

/-- **单位**：`ℱ[𝟙^B] = 𝒵`。 -/
theorem ins_unit (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) (B : Finset ι) :
    ins T w K (unit T w K B ∅) = gas T w K ∅ := by
  have := ins_unit_region (w := w) (K := K) (X₂ := ∅) (B := B) hrefl hsymm
    (fun x hx => absurd hx (notMem_empty x))
  simpa [ins] using this

end

end Polymer

end ConformalPhi4
