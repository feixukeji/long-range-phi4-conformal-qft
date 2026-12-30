/-
局部插入的组合部分（引理 9.2 的插入泛函、引理 9.5(b) 与归并公式 (9.1) 中的“单位”）。

插入用**锚块** `y` 实现：权 `v y = 0` 时，`gasOn T Λ v K` 只剩下恰有一个聚合物含 `y` 的项，所以它是
`K(X)`（`X ∋ y`）的线性泛函（`gasOn_anchor`）。因此插入的一步重整化群就是 `Step.fun_step` 本身。
`gas_unit`：把与 `B` 接触的聚合物归并，配分函数是“单位活动度” `unitA B` 的插入。
-/
import ConformalPhi4.GasRec

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Ins

open Polymer Cluster Extraction Step

open Classical in
section

variable {ι R : Type*} [CommRing R] (T : ι → ι → Prop)

/-- 挖去 `X` 之后的配分函数，聚合物都不接触 `X`。 -/
noncomputable def gOut (Λ : Finset ι) (v : ι → R) (K : Finset ι → R) (X : Finset ι) : R :=
  ∑ ℬ ∈ (fams T Λ).filter fun ℬ => ∀ Y ∈ ℬ, Apart T X Y,
    (∏ i ∈ Λ \ (X ∪ U ℬ), v i) * ∏ Y ∈ ℬ, K Y

/-- `Λ` 中都与 `B` 接触的族。 -/
noncomputable def fat (Λ B : Finset ι) : Finset (Finset (Finset ι)) :=
  (fams T Λ).filter fun 𝒜 => ∀ Y ∈ 𝒜, ¬ Apart T B Y

/-- 单位活动度 `𝟙^B(X)`。 -/
noncomputable def unitA (Λ : Finset ι) (v : ι → R) (K : Finset ι → R) (B X : Finset ι) : R :=
  ∑ 𝒜 ∈ (fat T Λ B).filter fun 𝒜 => B ∪ U 𝒜 = X, (∏ i ∈ B \ U 𝒜, v i) * ∏ Y ∈ 𝒜, K Y

variable {T}

lemma U_sub {Λ : Finset ι} {𝒴 : Finset (Finset ι)} (h : ∀ Y ∈ 𝒴, Y ⊆ Λ) : U 𝒴 ⊆ Λ := fun x hx => by
  obtain ⟨Y, hY, hxY⟩ := mem_U.1 hx; exact h Y hY hxY

lemma gOut_congr {Λ X : Finset ι} {v v' : ι → R} {K K' : Finset ι → R}
    (hrefl : ∀ x, T x x) (hv : ∀ i ∈ Λ, i ∉ X → v i = v' i)
    (hK : ∀ Y ⊆ Λ, Disjoint X Y → K Y = K' Y) : gOut T Λ v K X = gOut T Λ v' K' X := by
  refine sum_congr rfl fun ℬ hℬ => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hℬ
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hi
    exact hv i h3 fun h5 => h4 (mem_union_left _ h5)
  · exact prod_congr rfl fun Y hY => hK Y ((mem_fams.1 h1).1 Y hY) (apart_disjoint hrefl (h2 Y hY))

/-- 含 `y` 的聚合物至多一个；`v y = 0` 时恰有一个。 -/
theorem gasOn_anchor (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) {Λ : Finset ι} {y : ι}
    (hy : y ∈ Λ) {v : ι → R} (hv : v y = 0) (K : Finset ι → R) :
    gasOn T Λ v K = ∑ X ∈ (polys Λ).filter (fun X => y ∈ X), K X * gOut T Λ v K X := by
  have h1 : gasOn T Λ v K = ∑ 𝒴 ∈ (fams T Λ).filter (fun 𝒴 => y ∈ U 𝒴),
      (∏ i ∈ Λ \ U 𝒴, v i) * ∏ Y ∈ 𝒴, K Y := by
    rw [gasOn, ← sum_filter_add_sum_filter_not (fams T Λ) (fun 𝒴 => y ∈ U 𝒴)]
    refine (add_eq_left).2 (sum_eq_zero fun 𝒴 h𝒴 => ?_)
    rw [prod_eq_zero (mem_sdiff.2 ⟨hy, (mem_filter.1 h𝒴).2⟩) hv, zero_mul]
  rw [h1]
  simp only [gOut, mul_sum]
  rw [sum_sigma']
  symm
  have key : ∀ p : (_ : Finset ι) × Finset (Finset ι),
      p ∈ ((polys Λ).filter fun X => y ∈ X).sigma
        (fun X => (fams T Λ).filter fun ℬ => ∀ Y ∈ ℬ, Apart T X Y) →
      p.1 ⊆ Λ ∧ y ∈ p.1 ∧ (∀ Y ∈ p.2, Y ⊆ Λ) ∧ Fam T p.2 ∧ p.1 ∉ p.2 ∧
        (∀ Y ∈ p.2, y ∉ Y) ∧ ∀ Y ∈ p.2, Apart T p.1 Y := by
    rintro ⟨X, 𝒴⟩ hp
    simp only [mem_sigma, mem_filter, mem_polys, mem_fams] at hp
    obtain ⟨⟨⟨h2, _⟩, h3⟩, ⟨h4, h5⟩, h6⟩ := hp
    have h7 : ∀ Y ∈ 𝒴, y ∉ Y := fun Y hY hyY => h6 Y hY y h3 y hyY (hrefl y)
    exact ⟨h2, h3, h4, h5, fun h => h7 X h h3, h7, h6⟩
  refine sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := key p hp
    rw [mem_filter, mem_fams]
    refine ⟨⟨fun Y hY => ?_, fun Y hY => ?_, fun Y hY Y' hY' hne => ?_⟩,
      mem_U.2 ⟨p.1, mem_insert_self _ _, h3⟩⟩
    · rcases mem_insert.1 hY with rfl | hY
      · exact h2
      · exact h4 Y hY
    · rcases mem_insert.1 hY with rfl | hY
      · exact ⟨y, h3⟩
      · exact h5.1 Y hY
    · rcases mem_insert.1 hY with rfl | hY <;> rcases mem_insert.1 hY' with rfl | hY'
      · exact absurd rfl hne
      · exact h8 Y' hY'
      · exact apart_symm hsymm (h8 Y hY)
      · exact h5.2 Y hY Y' hY' hne
  · intro p hp p' hp' he
    obtain ⟨_, h3, _, _, h6, h7, _⟩ := key p hp
    obtain ⟨_, h3', _, _, h6', h7', _⟩ := key p' hp'
    have h8 : p.1 = p'.1 := by
      have : p.1 ∈ insert p'.1 p'.2 := he ▸ mem_insert_self _ _
      rcases mem_insert.1 this with h | h
      · exact h
      · exact absurd h3 (h7' _ h)
    have h9 : p.2 = p'.2 := by
      have h10 : (insert p.1 p.2).erase p.1 = (insert p'.1 p'.2).erase p'.1 := by
        rw [he, h8]
      rwa [erase_insert h6, erase_insert h6'] at h10
    obtain ⟨a, c⟩ := p
    obtain ⟨a', c'⟩ := p'
    simp only at h8 h9
    subst h8; subst h9; rfl
  · intro 𝒴 h𝒴
    rw [mem_filter, mem_fams] at h𝒴
    obtain ⟨⟨h2, h3⟩, h4⟩ := h𝒴
    obtain ⟨Y, hY, hyY⟩ := mem_U.1 h4
    refine ⟨⟨Y, 𝒴.erase Y⟩, ?_, insert_erase hY⟩
    simp only [mem_sigma, mem_filter, mem_polys, mem_fams]
    exact ⟨⟨⟨h2 Y hY, ⟨y, hyY⟩⟩, hyY⟩, ⟨fun Y' hY' => h2 Y' (mem_erase.1 hY').2,
      fun Y' hY' => h3.1 Y' (mem_erase.1 hY').2,
      fun Y' hY' Y'' hY'' => h3.2 Y' (mem_erase.1 hY').2 Y'' (mem_erase.1 hY'').2⟩,
      fun Y' hY' => h3.2 Y hY Y' (mem_erase.1 hY').2 (Ne.symm (mem_erase.1 hY').1)⟩
  · intro p hp
    obtain ⟨_, _, _, _, h6, _⟩ := key p hp
    rw [prod_insert h6]
    have h7 : U (insert p.1 p.2) = p.1 ∪ U p.2 := by rw [U, biUnion_insert]; rfl
    rw [h7]; ring

/-- **单位**：把与 `B` 接触的聚合物归到一起。 -/
theorem gas_unit (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) {Λ B : Finset ι}
    (hB : B ⊆ Λ) (v : ι → R) (K : Finset ι → R) :
    gasOn T Λ v K = ∑ X ∈ Λ.powerset, unitA T Λ v K B X * gOut T Λ v K X := by
  have hap : ∀ {X Y : Finset ι}, Apart T X Y → Apart T Y X := fun h => apart_symm hsymm h
  have hsubU : ∀ {𝒴 : Finset (Finset ι)}, (∀ Y ∈ 𝒴, Y ⊆ Λ) → U 𝒴 ⊆ Λ := fun h => U_sub h
  have h1 : ∑ X ∈ Λ.powerset, unitA T Λ v K B X * gOut T Λ v K X =
      ∑ 𝒜 ∈ fat T Λ B, ((∏ i ∈ B \ U 𝒜, v i) * ∏ Y ∈ 𝒜, K Y) * gOut T Λ v K (B ∪ U 𝒜) := by
    rw [← sum_fiberwise_of_maps_to (s := fat T Λ B) (t := Λ.powerset) (g := fun 𝒜 => B ∪ U 𝒜)
      fun 𝒜 h𝒜 => mem_powerset.2 (union_subset hB
        (hsubU (mem_fams.1 (mem_filter.1 h𝒜).1).1))]
    refine sum_congr rfl fun X _ => ?_
    rw [unitA, sum_mul]
    refine sum_congr rfl fun 𝒜 h𝒜 => ?_
    rw [(mem_filter.1 h𝒜).2]
  rw [h1]
  simp only [gOut, mul_sum]
  rw [sum_sigma', gasOn]
  symm
  refine sum_nbij' (fun p => p.1 ∪ p.2)
    (fun 𝒴 => ⟨𝒴.filter fun Y => ¬ Apart T B Y, 𝒴.filter fun Y => Apart T B Y⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨𝒜, ℬ⟩ hp
    simp only [mem_sigma, fat, mem_filter, mem_fams] at hp ⊢
    obtain ⟨⟨⟨hsA, h𝒜⟩, hAB⟩, ⟨hsB, hℬ⟩, hBX⟩ := hp
    have hcross : ∀ Y ∈ 𝒜, ∀ Y' ∈ ℬ, Apart T Y Y' := fun Y hY Y' hY' x hx y hy =>
      hBX Y' hY' x (mem_union_right _ (mem_U.2 ⟨Y, hY, hx⟩)) y hy
    refine ⟨fun Y hY => ?_, fun Y hY => ?_, fun Y hY Y' hY' hne => ?_⟩
    · rcases mem_union.1 hY with h | h
      · exact hsA Y h
      · exact hsB Y h
    · rcases mem_union.1 hY with h | h
      · exact h𝒜.1 Y h
      · exact hℬ.1 Y h
    · rcases mem_union.1 hY with h | h <;> rcases mem_union.1 hY' with h' | h'
      · exact h𝒜.2 Y h Y' h' hne
      · exact hcross Y h Y' h'
      · exact hap (hcross Y' h' Y h)
      · exact hℬ.2 Y h Y' h' hne
  · intro 𝒴 h𝒴
    simp only [mem_sigma, fat, mem_filter, mem_fams] at h𝒴 ⊢
    obtain ⟨hs, hne, hpair⟩ := h𝒴
    refine ⟨⟨⟨fun Y hY => hs Y hY.1, fun Y hY => hne Y (mem_filter.1 hY).1,
        fun Y hY Y' hY' h => hpair Y (mem_filter.1 hY).1 Y' (mem_filter.1 hY').1 h⟩,
      fun Y hY => hY.2⟩, ⟨fun Y hY => hs Y hY.1, fun Y hY => hne Y (mem_filter.1 hY).1,
        fun Y hY Y' hY' h => hpair Y (mem_filter.1 hY).1 Y' (mem_filter.1 hY').1 h⟩, ?_⟩
    rintro Y ⟨hY, hBY⟩ x hx y hy
    rcases mem_union.1 hx with h | h
    · exact hBY x h y hy
    · obtain ⟨Y', hY', hxY'⟩ := mem_U.1 h
      obtain ⟨hY'1, hY'2⟩ := mem_filter.1 hY'
      have hneq : Y' ≠ Y := fun he => hY'2 (he ▸ hBY)
      exact hpair Y' hY'1 Y hY hneq x hxY' y hy
  · rintro ⟨𝒜, ℬ⟩ hp
    simp only [mem_sigma, fat, mem_filter, mem_fams] at hp
    obtain ⟨⟨-, hAB⟩, -, hBX⟩ := hp
    have hℬB : ∀ Y ∈ ℬ, Apart T B Y := fun Y hY x hx y hy =>
      hBX Y hY x (mem_union_left _ hx) y hy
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
    simp only [mem_sigma, fat, mem_filter, mem_fams] at hp
    obtain ⟨⟨⟨hsA, h𝒜⟩, hAB⟩, ⟨hsB, hℬ⟩, hBX⟩ := hp
    have hℬB : ∀ Y ∈ ℬ, Apart T B Y := fun Y hY x hx y hy =>
      hBX Y hY x (mem_union_left _ hx) y hy
    have hd : Disjoint 𝒜 ℬ := disjoint_left.2 fun Y ha hb => hAB Y ha (hℬB Y hb)
    have hset : Λ \ U (𝒜 ∪ ℬ) = (B \ U 𝒜) ∪ (Λ \ ((B ∪ U 𝒜) ∪ U ℬ)) := by
      ext i
      have hi1 : i ∈ B → i ∈ Λ := fun h => hB h
      have hi2 : i ∈ B → i ∉ U ℬ := fun h h' => by
        obtain ⟨Y, hY, hiY⟩ := mem_U.1 h'
        exact disjoint_left.1 (apart_disjoint hrefl (hℬB Y hY)) h hiY
      simp only [U_union, mem_union, mem_sdiff]
      tauto
    have hdd : Disjoint (B \ U 𝒜) (Λ \ ((B ∪ U 𝒜) ∪ U ℬ)) := by
      refine disjoint_left.2 fun i hi hi' => ?_
      simp only [mem_sdiff, mem_union] at hi hi'
      tauto
    rw [hset, prod_union hdd, prod_union hd]
    ring

/-- 单位活动度减去主项 `v(B) 1_B`：至少有一个聚合物的项。 -/
lemma unitA_split (Λ : Finset ι) (v : ι → R) (K : Finset ι → R) (B X : Finset ι) :
    unitA T Λ v K B X = (if X = B then ∏ i ∈ B, v i else 0) +
      ∑ 𝒜 ∈ (fat T Λ B).filter (fun 𝒜 => B ∪ U 𝒜 = X ∧ 𝒜.Nonempty),
        (∏ i ∈ B \ U 𝒜, v i) * ∏ Y ∈ 𝒜, K Y := by
  have h0 : ∅ ∈ fat T Λ B := by
    refine mem_filter.2 ⟨mem_fams.2 ⟨fun Y hY => absurd hY (notMem_empty _), fun Y hY =>
      absurd hY (notMem_empty _), fun Y hY => absurd hY (notMem_empty _)⟩, fun Y hY =>
      absurd hY (notMem_empty _)⟩
  have hU0 : U (∅ : Finset (Finset ι)) = ∅ := biUnion_empty
  rw [unitA, ← sum_filter_add_sum_filter_not _ (fun 𝒜 : Finset (Finset ι) => 𝒜 = ∅)]
  congr 1
  · split_ifs with h
    · rw [sum_eq_single_of_mem ∅]
      · rw [hU0, Finset.sdiff_empty, prod_empty, mul_one]
      · exact mem_filter.2 ⟨mem_filter.2 ⟨h0, by rw [hU0, union_empty, h]⟩, rfl⟩
      · intro 𝒜 h𝒜 hne; exact absurd (mem_filter.1 h𝒜).2 hne
    · refine sum_eq_zero fun 𝒜 h𝒜 => ?_
      obtain ⟨h1, rfl⟩ := mem_filter.1 h𝒜
      have h2 := (mem_filter.1 h1).2
      rw [hU0, union_empty] at h2
      exact absurd h2.symm h
  · rw [filter_filter]
    refine sum_congr (filter_congr fun 𝒜 _ => ?_) fun _ _ => rfl
    rw [nonempty_iff_ne_empty]

end

end Ins

end ConformalPhi4
