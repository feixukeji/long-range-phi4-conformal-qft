/-
硬核聚合物气体的配分函数 `Ξ_X = ∑ ∏ z(Y)`：去掉一个块的递推，不接触区域的因子化。
-/
import ConformalPhi4.ConnStep

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace GasLog

open Polymer Cluster Extraction Step

open Classical in
section

variable {ι R : Type*} [CommRing R] (T : ι → ι → Prop)

/-- `Ξ_X = ∑_{𝒴} ∏_{Y ∈ 𝒴} z(Y)`，`𝒴` 取遍 `X` 中互不接触的聚合物族。 -/
noncomputable def Xi (z : Finset ι → R) (X : Finset ι) : R := ∑ 𝒴 ∈ fams T X, ∏ Y ∈ 𝒴, z Y

/-- `X` 中与 `Y` 不接触的块。 -/
noncomputable def off (X Y : Finset ι) : Finset ι := X.filter fun x => ∀ y ∈ Y, ¬ T y x

variable {T}

lemma Xi_empty (z : Finset ι → R) : Xi T z ∅ = 1 := by
  have h1 : fams T (∅ : Finset ι) = {∅} := by
    ext 𝒴
    rw [mem_fams, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      refine eq_empty_of_forall_notMem fun Y hY => ?_
      obtain ⟨x, hx⟩ := h2.1 Y hY
      exact notMem_empty x (h1 Y hY hx)
    · rintro rfl
      exact ⟨fun Y hY => absurd hY (notMem_empty _), fun Y hY => absurd hY (notMem_empty _),
        fun Y hY => absurd hY (notMem_empty _)⟩
  rw [Xi, h1, sum_singleton, prod_empty]

lemma off_subset (X Y : Finset ι) : off T X Y ⊆ X := filter_subset _ _

lemma notMem_off (hrefl : ∀ x, T x x) {X Y : Finset ι} {b : ι} (hb : b ∈ Y) : b ∉ off T X Y := by
  intro h; exact (mem_filter.1 h).2 b hb (hrefl b)

/-- **递推。** -/
theorem Xi_rec (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) (z : Finset ι → R)
    {X : Finset ι} {b : ι} (hb : b ∈ X) :
    Xi T z X = Xi T z (X.erase b) +
      ∑ Y ∈ X.powerset.filter (fun Y => b ∈ Y), z Y * Xi T z (off T X Y) := by
  have h1 : (fams T X).filter (fun 𝒴 => b ∉ U 𝒴) = fams T (X.erase b) := by
    ext 𝒴
    simp only [mem_filter, mem_fams]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun Y hY x hx => mem_erase.2 ⟨fun h => h3 (mem_U.2 ⟨Y, hY, h ▸ hx⟩), h1 Y hY hx⟩, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun Y hY => (h1 Y hY).trans (erase_subset _ _), h2⟩, fun h3 => ?_⟩
      obtain ⟨Y, hY, hbY⟩ := mem_U.1 h3
      exact (mem_erase.1 (h1 Y hY hbY)).1 rfl
  rw [Xi, ← sum_filter_add_sum_filter_not (fams T X) (fun 𝒴 => b ∉ U 𝒴), h1]
  congr 1
  simp only [Xi, mul_sum]
  rw [sum_sigma']
  symm
  have key : ∀ p : (_ : Finset ι) × Finset (Finset ι),
      p ∈ (X.powerset.filter fun Y => b ∈ Y).sigma (fun Y => fams T (off T X Y)) →
      p.1 ⊆ X ∧ b ∈ p.1 ∧ (∀ Y ∈ p.2, Y ⊆ off T X p.1) ∧ Fam T p.2 ∧ p.1 ∉ p.2 ∧
        ∀ Y ∈ p.2, b ∉ Y := by
    rintro ⟨Y, 𝒴⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset, mem_fams] at hp
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hp
    have h6 : ∀ Y' ∈ 𝒴, b ∉ Y' := fun Y' hY' hb' => notMem_off hrefl h3 (h4 Y' hY' hb')
    exact ⟨h2, h3, h4, h5, fun h7 => h6 Y h7 h3, h6⟩
  refine sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := key p hp
    rw [mem_filter, not_not, mem_fams]
    refine ⟨⟨fun Y hY => ?_, fun Y hY => ?_, fun Y hY Y' hY' hne => ?_⟩,
      mem_U.2 ⟨p.1, mem_insert_self _ _, h3⟩⟩
    · rcases mem_insert.1 hY with rfl | hY
      · exact h2
      · exact (h4 Y hY).trans (off_subset _ _)
    · rcases mem_insert.1 hY with rfl | hY
      · exact ⟨b, h3⟩
      · exact h5.1 Y hY
    · have h8 : ∀ Y ∈ p.2, Apart T p.1 Y := fun Y hY x hx y hy => (mem_filter.1 (h4 Y hY hy)).2 x hx
      rcases mem_insert.1 hY with rfl | hY <;> rcases mem_insert.1 hY' with rfl | hY'
      · exact absurd rfl hne
      · exact h8 Y' hY'
      · exact apart_symm hsymm (h8 Y hY)
      · exact h5.2 Y hY Y' hY' hne
  · intro p hp p' hp' he
    obtain ⟨_, h3, _, _, h6, h7⟩ := key p hp
    obtain ⟨_, h3', _, _, h6', h7'⟩ := key p' hp'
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
    rw [mem_filter, not_not, mem_fams] at h𝒴
    obtain ⟨⟨h2, h3⟩, h4⟩ := h𝒴
    obtain ⟨Y, hY, hbY⟩ := mem_U.1 h4
    refine ⟨⟨Y, 𝒴.erase Y⟩, ?_, insert_erase hY⟩
    simp only [mem_sigma, mem_filter, mem_powerset, mem_fams]
    refine ⟨⟨h2 Y hY, hbY⟩, fun Y' hY' x hx => ?_, fun Y' hY' => h3.1 Y' (mem_erase.1 hY').2,
      fun Y' hY' Y'' hY'' => h3.2 Y' (mem_erase.1 hY').2 Y'' (mem_erase.1 hY'').2⟩
    obtain ⟨h5, h6⟩ := mem_erase.1 hY'
    exact mem_filter.2 ⟨h2 Y' h6 hx, fun y hy => h3.2 Y hY Y' h6 (Ne.symm h5) y hy x hx⟩
  · intro p hp
    obtain ⟨_, _, _, _, h6, _⟩ := key p hp
    rw [prod_insert h6]

/-- 活动度为零的块可以去掉。 -/
lemma Xi_erase_of_zero (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) {z : Finset ι → R}
    {X : Finset ι} {b : ι} (h : ∀ Y, b ∈ Y → z Y = 0) : Xi T z (X.erase b) = Xi T z X := by
  by_cases hb : b ∈ X
  · rw [Xi_rec hrefl hsymm z hb, sum_eq_zero fun Y hY => ?_, add_zero]
    rw [h Y (mem_filter.1 hY).2, zero_mul]
  · rw [erase_eq_of_notMem hb]

/-- 连通的集合若含于两个不接触的集合之并，就含于其中之一。 -/
lemma conn_sub {A B Y : Finset ι} (hAB : Apart T A B) (hY : Conn T Y) (h : Y ⊆ A ∪ B) {b : ι}
    (hbY : b ∈ Y) (hbA : b ∈ A) : Y ⊆ A := by
  have h1 := hY.2 (Y ∩ A) inter_subset_left ⟨b, mem_inter.2 ⟨hbY, hbA⟩⟩ fun x hx y hy hy' => by
    have h2 : y ∈ B := (mem_union.1 (h hy)).resolve_left fun h3 => hy' (mem_inter.2 ⟨hy, h3⟩)
    exact hAB x (mem_inter.1 hx).2 y h2
  exact inter_eq_left.1 h1

/-- **不接触区域的因子化**，活动度支在连通的聚合物上。 -/
theorem Xi_mul (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) {z : Finset ι → R}
    (hz : ∀ Y, ¬ Conn T Y → z Y = 0) (A : Finset ι) : ∀ B, Apart T A B →
      Xi T z (A ∪ B) = Xi T z A * Xi T z B := by
  induction A using Finset.strongInduction with
  | H A ih =>
    intro B hAB
    rcases A.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · rw [empty_union, Xi_empty, one_mul]
    have hdis := apart_disjoint hrefl hAB
    have hbB : b ∉ B := disjoint_left.1 hdis hb
    rw [Xi_rec hrefl hsymm z (mem_union_left B hb), Xi_rec hrefl hsymm z hb, add_mul,
      erase_union_distrib, erase_eq_of_notMem hbB,
      ih _ (erase_ssubset hb) B (apart_mono (erase_subset _ _) subset_rfl hAB)]
    congr 1
    have h1 : ∀ Y ∈ (A ∪ B).powerset.filter (fun Y => b ∈ Y),
        z Y * Xi T z (off T (A ∪ B) Y) =
          if Y ⊆ A then z Y * Xi T z (off T A Y) * Xi T z B else 0 := by
      intro Y hY
      obtain ⟨h2, h3⟩ := mem_filter.1 hY
      split_ifs with hYA
      · have h4 : off T (A ∪ B) Y = off T A Y ∪ B := by
          rw [off, filter_union]
          congr 1
          exact filter_eq_self.2 fun x hx y hy => hAB y (hYA hy) x hx
        have h5 : off T A Y ⊂ A := ⟨off_subset _ _, fun h6 => notMem_off hrefl h3 (h6 hb)⟩
        rw [h4, ih _ h5 B (apart_mono (off_subset _ _) subset_rfl hAB), mul_assoc]
      · rw [hz Y fun hc => hYA (conn_sub hAB hc (mem_powerset.1 h2) h3 hb), zero_mul]
    rw [sum_congr rfl h1, ← sum_filter, sum_mul]
    refine sum_congr ?_ fun _ _ => rfl
    ext Y
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h2 => ⟨h2.2, h2.1.2⟩, fun h2 => ⟨⟨h2.1.trans subset_union_left, h2.2⟩, h2.1⟩⟩

/-! ### Möbius 反演 -/

/-- 与一个元素无关的集合函数，交错和为零。 -/
lemma alt_indep {b : ι} {Y : Finset ι} (hb : b ∈ Y) {g : Finset ι → ℝ}
    (hg : ∀ S ⊆ Y, g (S.erase b) = g S) : ∑ S ∈ Y.powerset, (-1 : ℝ) ^ (Y \ S).card * g S = 0 := by
  have h1 : ∀ S : Finset ι, b ∉ S → (insert b S).erase b = S := fun S h => erase_insert h
  refine sum_involution (fun S _ => if b ∈ S then S.erase b else insert b S) ?_ ?_ ?_ ?_
  · intro S hS
    have hSY := mem_powerset.1 hS
    split_ifs with h
    · have h2 : Y \ S.erase b = insert b (Y \ S) := by
        ext x; simp only [mem_sdiff, mem_erase, mem_insert]
        by_cases hx : x = b
        · subst hx; simp [hb]
        · simp [hx]
      rw [h2, card_insert_of_notMem fun h3 => (mem_sdiff.1 h3).2 h, hg S hSY, pow_succ]; ring
    · have h2 : Y \ S = insert b (Y \ insert b S) := by
        ext x; simp only [mem_sdiff, mem_insert]
        by_cases hx : x = b
        · subst hx; simp [hb, h]
        · simp [hx]
      have h3 := hg (insert b S) (insert_subset hb hSY)
      rw [h1 S h] at h3
      rw [h2, card_insert_of_notMem fun h4 => (mem_sdiff.1 h4).2 (mem_insert_self _ _), h3,
        pow_succ]
      ring
  · intro S hS _ he
    split_ifs at he with h
    · exact (notMem_erase b S) (by rw [he]; exact h)
    · exact h (he ▸ mem_insert_self _ _)
  · intro S hS
    split_ifs
    · exact mem_powerset.2 ((erase_subset _ _).trans (mem_powerset.1 hS))
    · exact mem_powerset.2 (insert_subset hb (mem_powerset.1 hS))
  · intro S hS
    by_cases h : b ∈ S
    · simp [h, insert_erase h]
    · simp [h, erase_insert h]

/-- **Möbius 反演**。 -/
theorem moebius (g : Finset ι → ℝ) (X : Finset ι) :
    ∑ Y ∈ X.powerset, ∑ S ∈ Y.powerset, (-1 : ℝ) ^ (Y \ S).card * g S = g X := by
  have h1 : ∑ Y ∈ X.powerset, ∑ S ∈ Y.powerset, (-1 : ℝ) ^ (Y \ S).card * g S =
      ∑ S ∈ X.powerset, ∑ Y ∈ X.powerset.filter (fun Y => S ⊆ Y), (-1 : ℝ) ^ (Y \ S).card * g S := by
    refine sum_comm' fun Y S => ?_
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => ⟨h.1.1, h.1.2⟩⟩
  rw [h1, sum_eq_single_of_mem X (mem_powerset_self X)]
  · have h2 : X.powerset.filter (fun Y => X ⊆ Y) = {X} := by
      ext Y; simp only [mem_filter, mem_powerset, mem_singleton]
      exact ⟨fun h => subset_antisymm h.1 h.2, fun h => h ▸ ⟨subset_rfl, subset_rfl⟩⟩
    rw [h2, sum_singleton, Finset.sdiff_self, card_empty, pow_zero, one_mul]
  · intro S hS hne
    have hSX := mem_powerset.1 hS
    obtain ⟨b, hbX, hbS⟩ := not_subset.1 fun h => hne (subset_antisymm hSX h)
    refine sum_involution (fun Y _ => if b ∈ Y then Y.erase b else insert b Y) ?_ ?_ ?_ ?_
    · intro Y hY
      obtain ⟨h2, h3⟩ := mem_filter.1 hY
      split_ifs with h
      · have h4 : Y \ S = insert b (Y.erase b \ S) := by
          ext x; simp only [mem_sdiff, mem_erase, mem_insert]
          by_cases hx : x = b
          · subst hx; simp [h, hbS]
          · simp [hx]
        rw [h4, card_insert_of_notMem (by simp), pow_succ]; ring
      · have h4 : insert b Y \ S = insert b (Y \ S) := insert_sdiff_of_notMem _ hbS
        rw [h4, card_insert_of_notMem fun h5 => h (mem_sdiff.1 h5).1, pow_succ]; ring
    · intro Y hY _ he
      split_ifs at he with h
      · exact (notMem_erase b Y) (by rw [he]; exact h)
      · exact h (he ▸ mem_insert_self _ _)
    · intro Y hY
      obtain ⟨h2, h3⟩ := mem_filter.1 hY
      split_ifs
      · exact mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans (mem_powerset.1 h2)),
          fun x hx => mem_erase.2 ⟨fun h5 => hbS (h5 ▸ hx), h3 hx⟩⟩
      · exact mem_filter.2 ⟨mem_powerset.2 (insert_subset hbX (mem_powerset.1 h2)),
          h3.trans (subset_insert _ _)⟩
    · intro Y hY
      by_cases h : b ∈ Y
      · simp [h, insert_erase h]
      · simp [h, erase_insert h]

end

end GasLog

end ConformalPhi4
