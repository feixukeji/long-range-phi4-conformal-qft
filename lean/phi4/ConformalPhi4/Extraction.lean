/-
抽取公式 [2, (3.14)–(3.21)]（文稿引理 9.2 的组合部分），有限环面，纯代数。

  `𝒵[w, K] = 𝒵[w', ℰ(K, F)]`，`w = e^{-V}`，`w' = e^{-V'}`，`V' = V - V_F`。

`F(X, Δ)` 以它的指数 `f X i = e^{F(X, Δ_i)}` 与逆 `fi X i = e^{-F(X, Δ_i)}` 的形式出现，所以结果对
任意交换环成立。
-/
import ConformalPhi4.Polymer
import ConformalPhi4.Cluster
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Extraction

open Polymer Cluster

open Classical in
section

variable {ι α R : Type*} [DecidableEq α] [CommRing R] {T : ι → ι → Prop}

/-- 区域 `Λ` 中的聚合物（这里不要求连通）。 -/
noncomputable def polys (Λ : Finset ι) : Finset (Finset ι) := Λ.powerset.filter Finset.Nonempty

/-- 区域 `Λ` 中互不接触的聚合物族。 -/
noncomputable def fams (T : ι → ι → Prop) (Λ : Finset ι) : Finset (Finset (Finset ι)) :=
  Λ.powerset.powerset.filter (Fam T)

lemma mem_polys {Λ Y : Finset ι} : Y ∈ polys Λ ↔ Y ⊆ Λ ∧ Y.Nonempty := by
  rw [polys, mem_filter, mem_powerset]

lemma mem_fams {T : ι → ι → Prop} {Λ : Finset ι} {𝒴 : Finset (Finset ι)} :
    𝒴 ∈ fams T Λ ↔ (∀ Y ∈ 𝒴, Y ⊆ Λ) ∧ Fam T 𝒴 := by
  rw [fams, mem_filter, mem_powerset]
  exact and_congr_left fun _ => ⟨fun h Y hY => mem_powerset.1 (h hY), fun h Y hY =>
    mem_powerset.2 (h Y hY)⟩

/-- 区域 `Λ` 的配分函数 `∑ e^{-V(Λ ∖ ⋃Y)} ∏ K(Y)`。 -/
noncomputable def gasOn (T : ι → ι → Prop) (Λ : Finset ι) (v : ι → R) (A : Finset ι → R) : R :=
  ∑ 𝒴 ∈ fams T Λ, (∏ i ∈ Λ \ U 𝒴, v i) * ∏ Y ∈ 𝒴, A Y

/-- 对象族的支集之并。 -/
noncomputable def supp (s : α → Finset ι) (𝒞 : Finset α) : Finset ι := 𝒞.biUnion s

/-- 对象之间的接触：相同，或支集接触。 -/
def tch (T : ι → ι → Prop) (s : α → Finset ι) (a b : α) : Prop := a = b ∨ ¬ Apart T (s a) (s b)

lemma apart_symm (hsymm : ∀ x y, T x y → T y x) {X Y : Finset ι} (h : Apart T X Y) :
    Apart T Y X := fun y hy x hx ht => h x hx y hy (hsymm _ _ ht)

lemma apart_disjoint (hrefl : ∀ x, T x x) {X Y : Finset ι} (h : Apart T X Y) : Disjoint X Y :=
  disjoint_left.2 fun x hx hy => h x hx x hy (hrefl x)

lemma apart_supp {s : α → Finset ι} {𝒜 : Finset α} {X : Finset ι} :
    Apart T (supp s 𝒜) X ↔ ∀ a ∈ 𝒜, Apart T (s a) X := by
  constructor
  · intro h a ha x hx y hy
    exact h x (mem_biUnion.2 ⟨a, ha, hx⟩) y hy
  · intro h x hx y hy
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 hx
    exact h a ha x hxa y hy

lemma far_iff {s : α → Finset ι} {𝒜 ℬ : Finset α} :
    Far (tch T s) 𝒜 ℬ ↔ Disjoint 𝒜 ℬ ∧ ∀ a ∈ 𝒜, ∀ b ∈ ℬ, Apart T (s a) (s b) := by
  constructor
  · intro h
    refine ⟨disjoint_left.2 fun a ha hb => h a ha a hb (Or.inl rfl), fun a ha b hb => ?_⟩
    by_contra hn; exact h a ha b hb (Or.inr hn)
  · rintro ⟨h1, h2⟩ a ha b hb (rfl | h)
    · exact disjoint_left.1 h1 ha hb
    · exact h (h2 a ha b hb)

/-- 连通对象族按支集归并得到的聚合物活动度。 -/
noncomputable def act (T : ι → ι → Prop) (s : α → Finset ι) (S : Finset α) (Φ : Finset α → R)
    (Y : Finset ι) : R :=
  ∑ 𝒜 ∈ (S.powerset.filter (Conn (tch T s))).filter (fun 𝒜 => supp s 𝒜 = Y), Φ 𝒜

/-- **一般的重组公式。** -/
theorem sum_eq_gas (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) (s : α → Finset ι)
    (S : Finset α) (hS : ∀ a ∈ S, (s a).Nonempty) {Λ : Finset ι} (hSΛ : ∀ a ∈ S, s a ⊆ Λ)
    {Φ : Finset α → R} (h0 : Φ ∅ = 1)
    (hΦ : ∀ 𝒜 ℬ, Far (tch T s) 𝒜 ℬ → Φ (𝒜 ∪ ℬ) = Φ 𝒜 * Φ ℬ) (h : Finset ι → R) :
    ∑ 𝒞 ∈ S.powerset, h (supp s 𝒞) * Φ 𝒞 =
      ∑ 𝒴 ∈ fams T Λ, h (U 𝒴) * ∏ Y ∈ 𝒴, act T s S Φ Y := by
  have hts : ∀ a b, tch T s a b → tch T s b a := by
    rintro a b (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr fun h' => h (apart_symm hsymm h')
  rw [sum_powerset_eq_sum_clusters hts h0 hΦ S (fun 𝒞 => h (supp s 𝒞))]
  set B := S.powerset.filter (Conn (tch T s)) with hB
  set ok : Finset ι → Finset ι → Prop := fun Y Y' => Y.Nonempty ∧ Apart T Y Y' with hok
  have hok' : ∀ k, ¬ ok k k := fun k ⟨⟨x, hx⟩, h⟩ => h x hx x hx (hrefl x)
  have hne : ∀ 𝒜 ∈ B, (supp s 𝒜).Nonempty := by
    intro 𝒜 h𝒜
    obtain ⟨h1, h2⟩ := mem_filter.1 h𝒜
    obtain ⟨a, ha⟩ := h2.1
    obtain ⟨x, hx⟩ := hS a (mem_powerset.1 h1 ha)
    exact ⟨x, mem_biUnion.2 ⟨a, ha, hx⟩⟩
  -- 族的条件用支集表达
  have hset : clusters (tch T s) S = B.powerset.filter (PW ok (supp s)) := by
    ext 𝒦
    simp only [mem_clusters, mem_filter, mem_powerset]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hsub : 𝒦 ⊆ B := fun 𝒜 h𝒜 => mem_filter.2 ⟨mem_powerset.2 (h1 𝒜 h𝒜), h2 𝒜 h𝒜⟩
      refine ⟨hsub, fun 𝒜 h𝒜 ℬ hℬ hn => ⟨hne 𝒜 (hsub h𝒜), ?_⟩⟩
      refine apart_supp.2 fun a ha => apart_symm hsymm (apart_supp.2 fun b hb => ?_)
      exact apart_symm hsymm ((far_iff.1 (h3 𝒜 h𝒜 ℬ hℬ hn)).2 a ha b hb)
    · rintro ⟨h1, h2⟩
      refine ⟨fun 𝒜 h𝒜 => mem_powerset.1 (mem_filter.1 (h1 h𝒜)).1,
        fun 𝒜 h𝒜 => (mem_filter.1 (h1 h𝒜)).2, fun 𝒜 h𝒜 ℬ hℬ hn => ?_⟩
      have h4 := (h2 𝒜 h𝒜 ℬ hℬ hn).2
      have h5 : ∀ a ∈ 𝒜, ∀ b ∈ ℬ, Apart T (s a) (s b) := fun a ha b hb =>
        apart_symm hsymm (apart_supp.1 (apart_symm hsymm (apart_supp.1 h4 a ha)) b hb)
      refine far_iff.2 ⟨disjoint_left.2 fun a ha hb => ?_, h5⟩
      obtain ⟨x, hx⟩ := hS a (mem_powerset.1 (mem_filter.1 (h1 h𝒜)).1 ha)
      exact h5 a ha a hb x hx x hx (hrefl x)
  have hU : ∀ 𝒦 : Finset (Finset α), supp s (𝒦.biUnion id) = U (𝒦.image (supp s)) := by
    intro 𝒦
    ext x
    simp only [supp, U, mem_biUnion, mem_image, id]
    constructor
    · rintro ⟨a, ⟨𝒜, h𝒜, ha⟩, hx⟩
      exact ⟨_, ⟨𝒜, h𝒜, rfl⟩, mem_biUnion.2 ⟨a, ha, hx⟩⟩
    · rintro ⟨_, ⟨𝒜, h𝒜, rfl⟩, hx⟩
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 hx
      exact ⟨a, ⟨𝒜, h𝒜, ha⟩, hxa⟩
  rw [hset]
  simp only [hU]
  rw [sum_regroup B (supp s) ok hok' Φ (fun 𝒴 => h (U 𝒴))]
  -- 与 `Fam` 比较
  refine sum_subset (fun 𝒴 h𝒴 => ?_) (fun 𝒴 h𝒴 hn => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 h𝒴
    refine mem_fams.2 ⟨fun Y hY => ?_, fun Y hY => ?_, fun Y hY Y' hY' hne' =>
      (h2 Y hY Y' hY' hne').2⟩
    · obtain ⟨𝒜, h𝒜, rfl⟩ := mem_image.1 (mem_powerset.1 h1 hY)
      exact biUnion_subset.2 fun a ha => hSΛ a (mem_powerset.1 (mem_filter.1 h𝒜).1 ha)
    · obtain ⟨𝒜, h𝒜, rfl⟩ := mem_image.1 (mem_powerset.1 h1 hY)
      exact hne 𝒜 h𝒜
  · have hF := (mem_fams.1 h𝒴).2
    have : ¬ 𝒴 ⊆ B.image (supp s) := fun hsub => hn (mem_filter.2 ⟨mem_powerset.2 hsub,
      fun Y hY Y' hY' hne' => ⟨hF.1 Y hY, hF.2 Y hY Y' hY' hne'⟩⟩)
    obtain ⟨Y, hY, hYB⟩ := not_subset.1 this
    rw [prod_eq_zero hY, mul_zero]
    refine sum_eq_zero fun 𝒜 h𝒜 => absurd ?_ hYB
    obtain ⟨h3, h4⟩ := mem_filter.1 h𝒜
    exact h4 ▸ mem_image_of_mem _ h3

/-- 团展开的特例：`∏_{W ∈ S} (1 + J W)`。 -/
theorem prod_one_add_eq (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x)
    (S : Finset (Finset ι)) (hS : ∀ W ∈ S, W.Nonempty) {Λ : Finset ι} (hSΛ : ∀ W ∈ S, W ⊆ Λ)
    (J : Finset ι → R) :
    ∏ W ∈ S, (1 + J W) =
      ∑ 𝒴 ∈ fams T Λ, ∏ Y ∈ 𝒴, act T id S (fun 𝒜 => ∏ W ∈ 𝒜, J W) Y := by
  have h := sum_eq_gas (R := R) hrefl hsymm id S hS hSΛ (Φ := fun 𝒜 => ∏ W ∈ 𝒜, J W) (by simp)
    (fun 𝒜 ℬ hf => prod_union (far_iff.1 hf).1) (fun _ => 1)
  simp only [one_mul] at h
  rw [← h, prod_one_add]

/-! ### 抽取公式 -/

/-- `∏_{i ∈ X} v i`。 -/
def wt (v : ι → R) (X : Finset ι) : R := ∏ i ∈ X, v i

lemma wt_union (v : ι → R) {X Y : Finset ι} (h : Disjoint X Y) :
    wt v (X ∪ Y) = wt v X * wt v Y := prod_union h

lemma wt_U (hrefl : ∀ x, T x x) (v : ι → R) {𝒱 : Finset (Finset ι)} (h : Fam T 𝒱) :
    wt v (U 𝒱) = ∏ V ∈ 𝒱, wt v V :=
  prod_biUnion fun V hV V' hV' hne => apart_disjoint hrefl (h.2 V hV V' hV' hne)

lemma U_eq_supp (𝒱 : Finset (Finset ι)) : U 𝒱 = supp id 𝒱 := rfl

lemma apart_U {𝒱 : Finset (Finset ι)} {X : Finset ι} :
    Apart T (U 𝒱) X ↔ ∀ V ∈ 𝒱, Apart T V X := apart_supp (s := id)

lemma apart_mono {X X' Y Y' : Finset ι} (hX : X' ⊆ X) (hY : Y' ⊆ Y) (h : Apart T X Y) :
    Apart T X' Y' := fun x hx y hy => h x (hX hx) y (hY hy)

/-- 把活动度 `A + w C` 展开。 -/
lemma sum_fam_add (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) (w : ι → R)
    (Λ : Finset ι) (A C : Finset ι → R) :
    ∑ 𝒴 ∈ fams T Λ, wt w (Λ \ U 𝒴) * ∏ Y ∈ 𝒴, (A Y + wt w Y * C Y) =
      ∑ 𝒵 ∈ fams T Λ, wt w (Λ \ U 𝒵) * (∏ Z ∈ 𝒵, A Z) *
        ∑ 𝒱 ∈ (fams T Λ).filter (fun 𝒱 => ∀ V ∈ 𝒱, Apart T (U 𝒵) V),
          ∏ V ∈ 𝒱, C V := by
  simp only [prod_add, mul_sum]
  rw [sum_sigma', sum_sigma']
  have hdis : ∀ {𝒵 𝒱 : Finset (Finset ι)}, Fam T 𝒵 → (∀ V ∈ 𝒱, Apart T (U 𝒵) V) →
      Disjoint 𝒵 𝒱 := by
    intro 𝒵 𝒱 h𝒵 h
    refine disjoint_left.2 fun Z hZ hZ' => ?_
    obtain ⟨x, hx⟩ := h𝒵.1 Z hZ
    exact h Z hZ' x (mem_U.2 ⟨Z, hZ, hx⟩) x hx (hrefl x)
  refine sum_nbij' (fun p => ⟨p.2, p.1 \ p.2⟩) (fun p => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨𝒴, t⟩ hp
    simp only [mem_sigma, mem_filter, mem_fams, mem_powerset, mem_sdiff] at hp ⊢
    obtain ⟨⟨hΛ, hF⟩, ht⟩ := hp
    refine ⟨⟨fun Y hY => hΛ Y (ht hY), fun Y hY => hF.1 Y (ht hY),
      fun Y hY Y' hY' => hF.2 Y (ht hY) Y' (ht hY')⟩,
      ⟨fun Y hY => hΛ Y hY.1, fun Y hY => hF.1 Y (mem_sdiff.1 hY).1,
        fun Y hY Y' hY' => hF.2 Y (mem_sdiff.1 hY).1 Y' (mem_sdiff.1 hY').1⟩, ?_⟩
    rintro V ⟨hV, hVt⟩
    exact apart_U.2 fun Z hZ => hF.2 Z (ht hZ) V hV fun h => hVt (h ▸ hZ)
  · rintro ⟨𝒵, 𝒱⟩ hp
    simp only [mem_sigma, mem_filter, mem_fams, mem_powerset] at hp ⊢
    obtain ⟨⟨hΛ, hF⟩, ⟨hΛ', hG⟩, h⟩ := hp
    refine ⟨⟨fun Y hY => (mem_union.1 hY).elim (hΛ Y) (hΛ' Y), fun Y hY => ?_,
      fun Y hY Y' hY' hne => ?_⟩, subset_union_left⟩
    · rcases mem_union.1 hY with h1 | h1
      · exact hF.1 Y h1
      · exact hG.1 Y h1
    · rcases mem_union.1 hY with h1 | h1 <;> rcases mem_union.1 hY' with h2 | h2
      · exact hF.2 Y h1 Y' h2 hne
      · exact apart_U.1 (h Y' h2) Y h1
      · exact apart_symm hsymm (apart_U.1 (h Y h1) Y' h2)
      · exact hG.2 Y h1 Y' h2 hne
  · rintro ⟨𝒴, t⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    simp only [union_sdiff_of_subset hp.2]
  · rintro ⟨𝒵, 𝒱⟩ hp
    simp only [mem_sigma, mem_filter, mem_fams] at hp
    have hd := hdis hp.1.2 hp.2.2
    simp only [union_sdiff_cancel_left hd]
  · rintro ⟨𝒴, t⟩ hp
    simp only [mem_sigma, mem_fams, mem_powerset] at hp
    obtain ⟨⟨hΛ, hF⟩, ht⟩ := hp
    have hG : Fam T (𝒴 \ t) := ⟨fun Y hY => hF.1 Y (mem_sdiff.1 hY).1,
      fun Y hY Y' hY' => hF.2 Y (mem_sdiff.1 hY).1 Y' (mem_sdiff.1 hY').1⟩
    have h1 : (Λ \ U t) = (Λ \ U 𝒴) ∪ U (𝒴 \ t) := by
      ext i
      simp only [mem_union, mem_U, mem_sdiff]
      constructor
      · rintro ⟨hiΛ, h⟩
        by_cases hi : ∃ Y ∈ 𝒴, i ∈ Y
        · obtain ⟨Y, hY, hiY⟩ := hi
          exact Or.inr ⟨Y, ⟨hY, fun hYt => h ⟨Y, hYt, hiY⟩⟩, hiY⟩
        · exact Or.inl ⟨hiΛ, hi⟩
      · rintro (⟨hiΛ, h⟩ | ⟨Y, ⟨hY, hYt⟩, hiY⟩)
        · exact ⟨hiΛ, fun ⟨Z, hZ, hiZ⟩ => h ⟨Z, ht hZ, hiZ⟩⟩
        · refine ⟨hΛ Y hY hiY, fun ⟨Z, hZ, hiZ⟩ => ?_⟩
          exact hF.2 Y hY Z (ht hZ) (fun he => hYt (he ▸ hZ)) i hiY i hiZ (hrefl i)
    have h2 : Disjoint (Λ \ U 𝒴) (U (𝒴 \ t)) := by
      refine disjoint_left.2 fun i hi hi' => (mem_sdiff.1 hi).2 ?_
      obtain ⟨Y, hY, hiY⟩ := mem_U.1 hi'
      exact mem_U.2 ⟨Y, (mem_sdiff.1 hY).1, hiY⟩
    simp only
    rw [h1, wt_union w h2, wt_U hrefl w hG, prod_mul_distrib]
    ring

variable (T)

/-- `J(W) = e^{F(W)} - 1`，`e^{F(W)} = ∏_{Δ ⊂ W} f(W, Δ)`。 -/
noncomputable def Jp (f : Finset ι → ι → R) (S : Finset (Finset ι)) (Y : Finset ι) : R :=
  act T id S (fun 𝒜 => ∏ W ∈ 𝒜, (wt (f W) W - 1)) Y

/-- `w' = e^{-V'}`，`V'(Δ) = V(Δ) - ∑_{W ⊃ Δ} F(W, Δ)`。 -/
noncomputable def newW (w : ι → R) (f : Finset ι → ι → R) (S : Finset (Finset ι)) (i : ι) : R :=
  w i * ∏ W ∈ S.filter (fun W => i ∈ W), f W i

/-- `K̃ = K - e^{-V} (e^F - 1)^+`，[2] (3.21)。 -/
noncomputable def Kt (w : ι → R) (K : Finset ι → R) (f : Finset ι → ι → R) (S : Finset (Finset ι))
    (Y : Finset ι) : R := K Y - wt w Y * Jp T f S Y

/-- 一组 `({Y_k}, {Z_j})` 的条件：`Y_k` 互不接触，每个 `Z_j` 与 `⋃ Y_k` 接触。 -/
def Valid (𝒞 : Finset (Finset ι ⊕ Finset ι)) : Prop :=
  PW (Apart T) id 𝒞.toLeft ∧ ∀ W ∈ 𝒞.toRight, ¬ Apart T (U 𝒞.toLeft) W

/-- [2] (3.19) 的求和项：`e^{-V'(W ∖ Y)} ∏ (e^{-F(Z_j, Z_j ∖ Y)} - 1) ∏ K̃(Y_k)`。 -/
noncomputable def term (w : ι → R) (K : Finset ι → R) (f fi : Finset ι → ι → R)
    (S : Finset (Finset ι)) (𝒞 : Finset (Finset ι ⊕ Finset ι)) : R :=
  if Valid T 𝒞 then
    wt (newW w f S) (supp (Sum.elim id id) 𝒞 \ U 𝒞.toLeft) * (∏ Y ∈ 𝒞.toLeft, Kt T w K f S Y) *
      ∏ W ∈ 𝒞.toRight, (wt (fi W) (W \ U 𝒞.toLeft) - 1)
  else 0

/-- **`ℰ(K, F)`**，[2] (3.19)：对连通且并为 `Y` 的 `({Y_k}, {Z_j})` 求和。 -/
noncomputable def extr (Λ : Finset ι) (w : ι → R) (K : Finset ι → R) (f fi : Finset ι → ι → R)
    (S : Finset (Finset ι)) (Y : Finset ι) : R :=
  act T (Sum.elim id id) ((polys Λ).disjSum S) (term T w K f fi S) Y

variable {T}

/-- 与 `X` 不接触的 `(e^F - 1)^+` 团之和。 -/
lemma sum_Jp (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) (f : Finset ι → ι → R)
    {S : Finset (Finset ι)} (hS : ∀ W ∈ S, W.Nonempty) {Λ : Finset ι} (hSΛ : ∀ W ∈ S, W ⊆ Λ)
    (X : Finset ι) :
    ∑ 𝒱 ∈ (fams T Λ).filter (fun 𝒱 => ∀ V ∈ 𝒱, Apart T X V), ∏ V ∈ 𝒱, Jp T f S V =
      ∏ W ∈ S.filter (Apart T X), wt (f W) W := by
  have h := prod_one_add_eq (R := R) hrefl hsymm (S.filter (Apart T X))
    (fun W hW => hS W (mem_filter.1 hW).1) (fun W hW => hSΛ W (mem_filter.1 hW).1)
    (fun W => wt (f W) W - 1)
  simp only [add_sub_cancel] at h
  rw [h, sum_filter]
  refine sum_congr rfl fun 𝒱 _ => ?_
  have key : ∀ V, act T id (S.filter (Apart T X)) (fun 𝒜 => ∏ W ∈ 𝒜, (wt (f W) W - 1)) V =
      if Apart T X V then Jp T f S V else 0 := by
    intro V
    split_ifs with hV
    · refine sum_congr ?_ fun _ _ => rfl
      ext 𝒜
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1.trans (filter_subset _ _), h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨fun W hW => mem_filter.2 ⟨h1 hW, ?_⟩, h2⟩, h3⟩
        exact apart_mono subset_rfl (h3 ▸ subset_biUnion_of_mem id hW) hV
    · refine sum_eq_zero fun 𝒜 h𝒜 => absurd ?_ hV
      obtain ⟨h1, h2⟩ := mem_filter.1 h𝒜
      have h3 := mem_powerset.1 (mem_filter.1 h1).1
      rw [← h2]
      exact apart_symm hsymm (apart_supp.2 fun W hW =>
        apart_symm hsymm (mem_filter.1 (h3 hW)).2)
  split_ifs with hall
  · exact prod_congr rfl fun V hV => by rw [key, if_pos (hall V hV)]
  · push Not at hall
    obtain ⟨V, hV, hnV⟩ := hall
    symm
    exact prod_eq_zero hV (by rw [key, if_neg hnV])

/-- 权的代数：`e^{-V((Λ \ X))} ∏_{W 不接触 X} e^{F(W)} = e^{-V'((Λ \ X))} ∏_{W 接触 X} e^{-F(W, W ∖ X)}`。 -/
lemma wt_newW (hrefl : ∀ x, T x x) (w : ι → R) {f fi : Finset ι → ι → R}
    (hf : ∀ W i, f W i * fi W i = 1) {S : Finset (Finset ι)} {Λ : Finset ι} (hSΛ : ∀ W ∈ S, W ⊆ Λ) (X : Finset ι) :
    wt w (Λ \ X) * ∏ W ∈ S.filter (Apart T X), wt (f W) W =
      wt (newW w f S) (Λ \ X) * ∏ W ∈ S.filter (fun W => ¬ Apart T X W), wt (fi W) (W \ X) := by
  have h1 : wt (newW w f S) (Λ \ X) = wt w (Λ \ X) * ∏ W ∈ S, wt (f W) (W \ X) := by
    simp only [wt, newW, prod_mul_distrib]
    congr 1
    refine prod_comm' fun i W => ?_
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨⟨_, h1⟩, h2, h3⟩; exact ⟨⟨h3, h1⟩, h2⟩
    · rintro ⟨⟨h3, h1⟩, h2⟩; exact ⟨⟨hSΛ W h2 h3, h1⟩, h2, h3⟩
  rw [h1, ← prod_filter_mul_prod_filter_not S (Apart T X)]
  have h2 : ∏ W ∈ S.filter (Apart T X), wt (f W) (W \ X) =
      ∏ W ∈ S.filter (Apart T X), wt (f W) W := by
    refine prod_congr rfl fun W hW => ?_
    have := apart_disjoint hrefl (mem_filter.1 hW).2
    rw [sdiff_eq_self_of_disjoint this.symm]
  have h3 : (∏ W ∈ S.filter (fun W => ¬ Apart T X W), wt (f W) (W \ X)) *
      ∏ W ∈ S.filter (fun W => ¬ Apart T X W), wt (fi W) (W \ X) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun W _ => ?_
    simp only [wt, ← prod_mul_distrib, hf, prod_const_one]
  rw [h2]
  calc _ = wt w (Λ \ X) * (∏ W ∈ S.filter (Apart T X), wt (f W) W) * 1 := by ring
    _ = _ := by rw [← h3]; ring

/-- `term` 在互不接触的并上可乘。 -/
lemma term_union (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) (w : ι → R)
    (K : Finset ι → R) (f fi : Finset ι → ι → R) (S : Finset (Finset ι))
    (𝒜 ℬ : Finset (Finset ι ⊕ Finset ι)) (h : Far (tch T (Sum.elim id id)) 𝒜 ℬ) :
    term T w K f fi S (𝒜 ∪ ℬ) = term T w K f fi S 𝒜 * term T w K f fi S ℬ := by
  obtain ⟨hd, ha⟩ := far_iff.1 h
  have hdL : Disjoint 𝒜.toLeft ℬ.toLeft := disjoint_left.2 fun Y h1 h2 =>
    disjoint_left.1 hd (mem_toLeft.1 h1) (mem_toLeft.1 h2)
  have hdR : Disjoint 𝒜.toRight ℬ.toRight := disjoint_left.2 fun Y h1 h2 =>
    disjoint_left.1 hd (mem_toRight.1 h1) (mem_toRight.1 h2)
  have hLL : ∀ Y ∈ 𝒜.toLeft, ∀ Y' ∈ ℬ.toLeft, Apart T Y Y' := fun Y hY Y' hY' =>
    ha _ (mem_toLeft.1 hY) _ (mem_toLeft.1 hY')
  have hRL : ∀ W ∈ 𝒜.toRight, Apart T (U ℬ.toLeft) W := fun W hW => apart_U.2 fun Y hY =>
    apart_symm hsymm (ha _ (mem_toRight.1 hW) _ (mem_toLeft.1 hY))
  have hLR : ∀ W ∈ ℬ.toRight, Apart T (U 𝒜.toLeft) W := fun W hW => apart_U.2 fun Y hY =>
    ha _ (mem_toLeft.1 hY) _ (mem_toRight.1 hW)
  have hUU : U (𝒜 ∪ ℬ).toLeft = U 𝒜.toLeft ∪ U ℬ.toLeft := by rw [toLeft_union, U_union]
  have hapU : ∀ {X Y W : Finset ι}, Apart T (X ∪ Y) W ↔ Apart T X W ∧ Apart T Y W := by
    intro X Y W
    constructor
    · exact fun h => ⟨apart_mono subset_union_left subset_rfl h,
        apart_mono subset_union_right subset_rfl h⟩
    · rintro ⟨h1, h2⟩ x hx y hy
      rcases mem_union.1 hx with hx | hx
      · exact h1 x hx y hy
      · exact h2 x hx y hy
  have hV : Valid T (𝒜 ∪ ℬ) ↔ Valid T 𝒜 ∧ Valid T ℬ := by
    simp only [Valid, hUU]
    rw [toLeft_union, toRight_union]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun Y hY Y' hY' => h1 Y (mem_union_left _ hY) Y' (mem_union_left _ hY'),
        fun W hW hap => h2 W (mem_union_left _ hW) (hapU.2 ⟨hap, hRL W hW⟩)⟩,
        ⟨fun Y hY Y' hY' => h1 Y (mem_union_right _ hY) Y' (mem_union_right _ hY'),
        fun W hW hap => h2 W (mem_union_right _ hW) (hapU.2 ⟨hLR W hW, hap⟩)⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun Y hY Y' hY' hne => ?_, fun W hW hap => ?_⟩
      · rcases mem_union.1 hY with h5 | h5 <;> rcases mem_union.1 hY' with h6 | h6
        · exact h1 Y h5 Y' h6 hne
        · exact hLL Y h5 Y' h6
        · exact apart_symm hsymm (hLL Y' h6 Y h5)
        · exact h3 Y h5 Y' h6 hne
      · rcases mem_union.1 hW with h5 | h5
        · exact h2 W h5 (hapU.1 hap).1
        · exact h4 W h5 (hapU.1 hap).2
  by_cases hA : Valid T 𝒜
  swap
  · rw [term, term, if_neg hA, if_neg fun h => hA (hV.1 h).1, zero_mul]
  by_cases hB : Valid T ℬ
  swap
  · rw [term, term, term, if_neg hB, if_neg fun h => hB (hV.1 h).2, mul_zero]
  rw [term, term, term, if_pos hA, if_pos hB, if_pos (hV.2 ⟨hA, hB⟩)]
  set s : Finset ι ⊕ Finset ι → Finset ι := Sum.elim id id with hs
  have hsU : ∀ 𝒞 : Finset (Finset ι ⊕ Finset ι), U 𝒞.toLeft ⊆ supp s 𝒞 := by
    intro 𝒞 x hx
    obtain ⟨Y, hY, hxY⟩ := mem_U.1 hx
    exact mem_biUnion.2 ⟨_, mem_toLeft.1 hY, hxY⟩
  have hss : Disjoint (supp s 𝒜) (supp s ℬ) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, ha', hxa⟩ := mem_biUnion.1 hx
    obtain ⟨b, hb', hxb⟩ := mem_biUnion.1 hx'
    exact ha a ha' b hb' x hxa x hxb (hrefl x)
  have hsupp : supp s (𝒜 ∪ ℬ) \ U (𝒜 ∪ ℬ).toLeft =
      (supp s 𝒜 \ U 𝒜.toLeft) ∪ (supp s ℬ \ U ℬ.toLeft) := by
    ext x
    have h1 : x ∈ supp s 𝒜 → x ∉ U ℬ.toLeft := fun h h' =>
      disjoint_left.1 hss h (hsU ℬ h')
    have h2 : x ∈ supp s ℬ → x ∉ U 𝒜.toLeft := fun h h' =>
      disjoint_left.1 hss (hsU 𝒜 h') h
    have h3 : x ∈ supp s (𝒜 ∪ ℬ) ↔ x ∈ supp s 𝒜 ∨ x ∈ supp s ℬ := by
      simp only [supp, mem_biUnion, mem_union]
      constructor
      · rintro ⟨a, ha1 | ha1, hx⟩
        · exact Or.inl ⟨a, ha1, hx⟩
        · exact Or.inr ⟨a, ha1, hx⟩
      · rintro (⟨a, ha1, hx⟩ | ⟨a, ha1, hx⟩)
        · exact ⟨a, Or.inl ha1, hx⟩
        · exact ⟨a, Or.inr ha1, hx⟩
    rw [hUU]
    simp only [mem_sdiff, mem_union, h3]
    tauto
  have hdd : Disjoint (supp s 𝒜 \ U 𝒜.toLeft) (supp s ℬ \ U ℬ.toLeft) :=
    hss.mono sdiff_subset sdiff_subset
  have hR1 : ∏ W ∈ 𝒜.toRight, (wt (fi W) (W \ U (𝒜 ∪ ℬ).toLeft) - 1) =
      ∏ W ∈ 𝒜.toRight, (wt (fi W) (W \ U 𝒜.toLeft) - 1) := by
    refine prod_congr rfl fun W hW => ?_
    congr 2
    have := disjoint_left.1 (apart_disjoint hrefl (hRL W hW))
    ext x
    rw [hUU]
    simp only [mem_sdiff, mem_union]
    constructor
    · exact fun h => ⟨h.1, fun h' => h.2 (Or.inl h')⟩
    · exact fun h => ⟨h.1, fun h' => h'.elim h.2 fun h'' => this h'' h.1⟩
  have hR2 : ∏ W ∈ ℬ.toRight, (wt (fi W) (W \ U (𝒜 ∪ ℬ).toLeft) - 1) =
      ∏ W ∈ ℬ.toRight, (wt (fi W) (W \ U ℬ.toLeft) - 1) := by
    refine prod_congr rfl fun W hW => ?_
    congr 2
    have := disjoint_left.1 (apart_disjoint hrefl (hLR W hW))
    ext x
    rw [hUU]
    simp only [mem_sdiff, mem_union]
    constructor
    · exact fun h => ⟨h.1, fun h' => h.2 (Or.inr h')⟩
    · exact fun h => ⟨h.1, fun h' => h'.elim (fun h'' => this h'' h.1) h.2⟩
  rw [hsupp, wt_union _ hdd, toLeft_union, toRight_union, prod_union hdL, prod_union hdR]
  rw [toLeft_union] at hR1 hR2
  rw [hR1, hR2]
  ring

/-- 整个有限环面的配分函数是 `Λ = univ` 的情形。 -/
lemma gas_empty [Fintype ι] (v : ι → R) (A : Finset ι → R) : gas T v A ∅ = gasOn T univ v A := by
  have h1 : ∀ 𝒴 : Finset (Finset ι), (Fam T 𝒴 ∧ ∀ Y ∈ 𝒴, Apart T ∅ Y) ↔ Fam T 𝒴 := fun 𝒴 =>
    ⟨fun h => h.1, fun h => ⟨h, fun Y _ x hx => absurd hx (notMem_empty x)⟩⟩
  have h2 : fams T (univ : Finset ι) = univ.filter (Fam T) := by
    ext 𝒴; simp [mem_fams]
  simp only [gas, gasOn, h1, h2, empty_union, compl_eq_univ_sdiff]

/-- **抽取公式** [2, (3.14)–(3.21)]：`𝒵[e^{-V}, K] = 𝒵[e^{-V'}, ℰ(K, F)]`。
`S` 是 `F` 的支集（小集的有限集合），`f = e^F`，`fi = e^{-F}`。 -/
theorem extraction (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) (w : ι → R)
    (K : Finset ι → R) {f fi : Finset ι → ι → R} (hf : ∀ W i, f W i * fi W i = 1)
    {S : Finset (Finset ι)} (hS : ∀ W ∈ S, W.Nonempty) {Λ : Finset ι} (hSΛ : ∀ W ∈ S, W ⊆ Λ) :
    gasOn T Λ w K = gasOn T Λ (newW w f S) (extr T Λ w K f fi S) := by
  change ∑ 𝒴 ∈ fams T Λ, wt w (Λ \ U 𝒴) * ∏ Y ∈ 𝒴, K Y =
    ∑ 𝒴 ∈ fams T Λ, wt (newW w f S) (Λ \ U 𝒴) * ∏ Y ∈ 𝒴, extr T Λ w K f fi S Y
  have hK : ∀ Y, K Y = Kt T w K f S Y + wt w Y * Jp T f S Y := fun Y => by rw [Kt]; ring
  have e1 : ∑ 𝒴 ∈ fams T Λ, wt w (Λ \ U 𝒴) * ∏ Y ∈ 𝒴, K Y =
      ∑ 𝒴 ∈ fams T Λ, wt w (Λ \ U 𝒴) *
        ∏ Y ∈ 𝒴, (Kt T w K f S Y + wt w Y * Jp T f S Y) :=
    sum_congr rfl fun 𝒴 _ => by rw [prod_congr rfl fun Y _ => hK Y]
  rw [e1, sum_fam_add hrefl hsymm]
  simp only [sum_Jp hrefl hsymm f hS hSΛ]
  -- 对象 `Y_k ⊕ Z_j` 上的求和
  set s : Finset ι ⊕ Finset ι → Finset ι := Sum.elim id id with hs
  have hne : ∀ a ∈ (polys Λ).disjSum S, (s a).Nonempty := by
    intro a ha
    rcases mem_disjSum.1 ha with ⟨Y, hY, rfl⟩ | ⟨W, hW, rfl⟩
    · exact (mem_polys.1 hY).2
    · exact hS W hW
  have hsΛ : ∀ a ∈ (polys Λ).disjSum S, s a ⊆ Λ := by
    intro a ha
    rcases mem_disjSum.1 ha with ⟨Y, hY, rfl⟩ | ⟨W, hW, rfl⟩
    · exact (mem_polys.1 hY).1
    · exact hSΛ W hW
  have h0 : term T w K f fi S ∅ = 1 := by
    have : Valid T (∅ : Finset (Finset ι ⊕ Finset ι)) :=
      ⟨fun Y hY => by simp at hY, fun W hW => by simp at hW⟩
    have hl : (∅ : Finset (Finset ι ⊕ Finset ι)).toLeft = ∅ := by ext; simp
    have hr : (∅ : Finset (Finset ι ⊕ Finset ι)).toRight = ∅ := by ext; simp
    rw [term, if_pos this, hl, hr]
    simp [supp, wt]
  have key := sum_eq_gas hrefl hsymm s _ hne hsΛ h0 (term_union hrefl hsymm w K f fi S)
    (fun X => wt (newW w f S) (Λ \ X))
  refine Eq.trans ?_ key
  have e2 : ∀ 𝒵 ∈ fams T Λ, wt w (Λ \ U 𝒵) * (∏ Z ∈ 𝒵, Kt T w K f S Z) *
      ∏ W ∈ S.filter (Apart T (U 𝒵)), wt (f W) W =
      ∑ 𝒲 ∈ (S.filter fun W => ¬ Apart T (U 𝒵) W).powerset, wt (newW w f S) (Λ \ U 𝒵) *
        (∏ Z ∈ 𝒵, Kt T w K f S Z) * ∏ W ∈ 𝒲, (wt (fi W) (W \ U 𝒵) - 1) := by
    intro 𝒵 _
    rw [← mul_sum, ← prod_one_add]
    simp only [add_sub_cancel]
    have := wt_newW hrefl w hf hSΛ (U 𝒵)
    calc _ = (wt w (Λ \ U 𝒵) * ∏ W ∈ S.filter (Apart T (U 𝒵)), wt (f W) W) *
          ∏ Z ∈ 𝒵, Kt T w K f S Z := by ring
      _ = _ := by rw [this]; ring
  rw [sum_congr rfl e2, sum_sigma']
  symm
  have hzero : ∀ 𝒞 ∈ ((polys Λ).disjSum S).powerset,
      𝒞 ∉ (((polys Λ).disjSum S).powerset).filter (Valid T) →
      wt (newW w f S) (Λ \ supp s 𝒞) * term T w K f fi S 𝒞 = 0 := by
    intro 𝒞 h1 h2
    rw [term, if_neg fun h => h2 (mem_filter.2 ⟨h1, h⟩), mul_zero]
  rw [← sum_subset (filter_subset _ _) hzero]
  refine sum_nbij' (fun 𝒞 => ⟨𝒞.toLeft, 𝒞.toRight⟩) (fun p => p.1.disjSum p.2) ?_ ?_ ?_ ?_ ?_
  · intro 𝒞 h𝒞
    simp only [mem_filter, mem_powerset, subset_disjSum] at h𝒞
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h𝒞
    simp only [mem_sigma, mem_fams, mem_powerset]
    exact ⟨⟨fun Y hY => (mem_polys.1 (h1 hY)).1, fun Y hY => (mem_polys.1 (h1 hY)).2, h3⟩, fun W hW => mem_filter.2 ⟨h2 hW, h4 W hW⟩⟩
  · rintro ⟨𝒵, 𝒲⟩ hp
    simp only [mem_sigma, mem_fams, mem_powerset] at hp
    obtain ⟨⟨h0, h1⟩, h2⟩ := hp
    simp only [mem_filter, mem_powerset, subset_disjSum, toLeft_disjSum, toRight_disjSum, Valid]
    exact ⟨⟨fun Y hY => mem_polys.2 ⟨h0 Y hY, h1.1 Y hY⟩, fun W hW => (mem_filter.1 (h2 hW)).1⟩,
      h1.2, fun W hW => (mem_filter.1 (h2 hW)).2⟩
  · intro 𝒞 _; exact toLeft_disjSum_toRight
  · rintro ⟨𝒵, 𝒲⟩ _; simp only [toLeft_disjSum, toRight_disjSum]
  · intro 𝒞 h𝒞
    have hval := (mem_filter.1 h𝒞).2
    rw [term, if_pos hval]
    have hsub : U 𝒞.toLeft ⊆ supp s 𝒞 := by
      intro x hx
      obtain ⟨Y, hY, hxY⟩ := mem_U.1 hx
      exact mem_biUnion.2 ⟨_, mem_toLeft.1 hY, hxY⟩
    have h1 : (Λ \ U 𝒞.toLeft) = (Λ \ supp s 𝒞) ∪ (supp s 𝒞 \ U 𝒞.toLeft) := by
      ext x
      have := @hsub x
      have h5 : x ∈ supp s 𝒞 → x ∈ Λ := fun hx => by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 hx
        exact hsΛ a (mem_powerset.1 (mem_filter.1 h𝒞).1 ha) hxa
      simp only [mem_union, mem_sdiff]
      tauto
    have h2 : Disjoint (Λ \ supp s 𝒞) (supp s 𝒞 \ U 𝒞.toLeft) :=
      disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 (mem_sdiff.1 hx').1
    simp only
    rw [h1, wt_union _ h2]
    ring

end

end Extraction

end ConformalPhi4

