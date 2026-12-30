/-
有限集按连通分支分解的求和恒等式（第 9.1 节与 [2] 第 3 节反复使用的组合事实）。

  * `sum_powerset_eq_sum_clusters`：若 `Φ` 在互不接触的并上可乘，则 `∑_{𝒞 ⊆ S} h(𝒞) Φ(𝒞)` 等于对
    互不接触的连通族 `𝒦` 求 `h(⋃𝒦) ∏_{𝒜 ∈ 𝒦} Φ(𝒜)` 之和；
  * `sum_regroup`：把对象按“支集”归并成聚合物。
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Cluster

open Classical in
section

variable {α R : Type*} [DecidableEq α] [CommRing R] (r : α → α → Prop)

/-- 两个集合之间没有接触。 -/
def Far (𝒜 ℬ : Finset α) : Prop := ∀ a ∈ 𝒜, ∀ b ∈ ℬ, ¬ r a b

/-- `𝒜` 在 `𝒞` 中是闭的：`𝒜` 与 `𝒞 ∖ 𝒜` 不接触。 -/
def Closed (𝒞 𝒜 : Finset α) : Prop := ∀ x ∈ 𝒜, ∀ y ∈ 𝒞, y ∉ 𝒜 → ¬ r x y

/-- 连通：非空，且没有非空的真闭子集。 -/
def Conn (𝒞 : Finset α) : Prop :=
  𝒞.Nonempty ∧ ∀ 𝒜 ⊆ 𝒞, 𝒜.Nonempty → Closed r 𝒞 𝒜 → 𝒜 = 𝒞

/-- `a` 的连通分支：含 `a` 的一切闭子集之交。 -/
noncomputable def comp (𝒞 : Finset α) (a : α) : Finset α :=
  𝒞.filter fun b => ∀ 𝒜 ⊆ 𝒞, a ∈ 𝒜 → Closed r 𝒞 𝒜 → b ∈ 𝒜

variable {r}

lemma comp_subset (𝒞 : Finset α) (a : α) : comp r 𝒞 a ⊆ 𝒞 := filter_subset _ _

lemma mem_comp_self {𝒞 : Finset α} {a : α} (ha : a ∈ 𝒞) : a ∈ comp r 𝒞 a :=
  mem_filter.2 ⟨ha, fun _ _ h _ => h⟩

lemma comp_min {𝒞 𝒜 : Finset α} {a : α} (h𝒜 : 𝒜 ⊆ 𝒞) (ha : a ∈ 𝒜) (hc : Closed r 𝒞 𝒜) :
    comp r 𝒞 a ⊆ 𝒜 := fun _ hb => (mem_filter.1 hb).2 𝒜 h𝒜 ha hc

lemma closed_comp (𝒞 : Finset α) (a : α) : Closed r 𝒞 (comp r 𝒞 a) := by
  intro x hx y hy hyn hxy
  refine hyn (mem_filter.2 ⟨hy, fun 𝒜 h𝒜 ha hc => ?_⟩)
  by_contra hy𝒜
  exact hc x ((mem_filter.1 hx).2 𝒜 h𝒜 ha hc) y hy hy𝒜 hxy

lemma conn_comp (hs : ∀ x y, r x y → r y x) {𝒞 : Finset α} {a : α} (ha : a ∈ 𝒞) :
    Conn r (comp r 𝒞 a) := by
  refine ⟨⟨a, mem_comp_self ha⟩, fun 𝒜 h𝒜 hne hc => ?_⟩
  have hc' : Closed r 𝒞 𝒜 := by
    intro x hx y hy hyn hxy
    by_cases hyc : y ∈ comp r 𝒞 a
    · exact hc x hx y hyc hyn hxy
    · exact closed_comp 𝒞 a x (h𝒜 hx) y hy hyc hxy
  by_cases ha𝒜 : a ∈ 𝒜
  · exact h𝒜.antisymm (comp_min (h𝒜.trans (comp_subset _ _)) ha𝒜 hc')
  · exfalso
    obtain ⟨x, hx⟩ := hne
    have h1 : Closed r 𝒞 (comp r 𝒞 a \ 𝒜) := by
      intro u hu y hy hyn huy
      obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
      by_cases hyc : y ∈ comp r 𝒞 a
      · have hy𝒜 : y ∈ 𝒜 := by
          by_contra h; exact hyn (mem_sdiff.2 ⟨hyc, h⟩)
        exact hc y hy𝒜 u hu1 hu2 (hs _ _ huy)
      · exact closed_comp 𝒞 a u hu1 y hy hyc huy
    have h2 := comp_min (sdiff_subset.trans (comp_subset 𝒞 a))
      (mem_sdiff.2 ⟨mem_comp_self ha, ha𝒜⟩) h1
    exact (mem_sdiff.1 (h2 (h𝒜 hx))).2 hx

/-- 两个连通分支或相同，或不接触。 -/
lemma comp_far (hs : ∀ x y, r x y → r y x) {𝒞 : Finset α} {a b : α} (ha : a ∈ 𝒞) (hb : b ∈ 𝒞)
    (hne : comp r 𝒞 a ≠ comp r 𝒞 b) : Far r (comp r 𝒞 a) (comp r 𝒞 b) := by
  intro x hx y hy hxy
  apply hne
  have hya : y ∈ comp r 𝒞 a := by
    by_contra h; exact closed_comp 𝒞 a x hx y (comp_subset _ _ hy) h hxy
  have key : ∀ c d, c ∈ 𝒞 → y ∈ comp r 𝒞 c → y ∈ comp r 𝒞 d →
      comp r 𝒞 c ∩ comp r 𝒞 d = comp r 𝒞 c := by
    intro c d hc h1 h2
    refine (conn_comp hs hc).2 _ inter_subset_left ⟨y, mem_inter.2 ⟨h1, h2⟩⟩ ?_
    intro u hu v hv hvn huv
    refine hvn (mem_inter.2 ⟨hv, ?_⟩)
    by_contra h
    exact closed_comp 𝒞 d u (mem_inter.1 hu).2 v (comp_subset _ _ hv) h huv
  rw [← key a b ha hya hy, inter_comm, key b a hb hy hya]

/-- 两两不接触的连通族，成员含于 `S`。 -/
noncomputable def clusters (r : α → α → Prop) (S : Finset α) : Finset (Finset (Finset α)) :=
  S.powerset.powerset.filter fun 𝒦 =>
    (∀ 𝒜 ∈ 𝒦, Conn r 𝒜) ∧ ∀ 𝒜 ∈ 𝒦, ∀ ℬ ∈ 𝒦, 𝒜 ≠ ℬ → Far r 𝒜 ℬ

lemma mem_clusters {S : Finset α} {𝒦 : Finset (Finset α)} : 𝒦 ∈ clusters r S ↔
    (∀ 𝒜 ∈ 𝒦, 𝒜 ⊆ S) ∧ (∀ 𝒜 ∈ 𝒦, Conn r 𝒜) ∧
      ∀ 𝒜 ∈ 𝒦, ∀ ℬ ∈ 𝒦, 𝒜 ≠ ℬ → Far r 𝒜 ℬ := by
  simp only [clusters, mem_filter, mem_powerset]
  refine and_congr_left fun _ => ⟨fun h 𝒜 h𝒜 => mem_powerset.1 (h h𝒜), fun h 𝒜 h𝒜 =>
    mem_powerset.2 (h 𝒜 h𝒜)⟩

/-- 族 `𝒦` 的并里，`𝒜 ∈ 𝒦` 的点的连通分支就是 `𝒜`。 -/
lemma comp_biUnion {𝒦 : Finset (Finset α)} (hc : ∀ 𝒜 ∈ 𝒦, Conn r 𝒜)
    (hf : ∀ 𝒜 ∈ 𝒦, ∀ ℬ ∈ 𝒦, 𝒜 ≠ ℬ → Far r 𝒜 ℬ) {𝒜 : Finset α} (h𝒜 : 𝒜 ∈ 𝒦) {a : α}
    (ha : a ∈ 𝒜) : comp r (𝒦.biUnion id) a = 𝒜 := by
  have hsub : 𝒜 ⊆ 𝒦.biUnion id := subset_biUnion_of_mem id h𝒜
  have hcl : Closed r (𝒦.biUnion id) 𝒜 := by
    intro x hx y hy hyn
    obtain ⟨ℬ, hℬ, hyℬ⟩ := mem_biUnion.1 hy
    have hne : 𝒜 ≠ ℬ := fun h => hyn (h ▸ hyℬ)
    exact hf 𝒜 h𝒜 ℬ hℬ hne x hx y hyℬ
  have h1 : comp r (𝒦.biUnion id) a ⊆ 𝒜 := comp_min hsub ha hcl
  refine (hc 𝒜 h𝒜).2 _ h1 ⟨a, mem_comp_self (hsub ha)⟩ fun x hx y hy hyn => ?_
  exact closed_comp _ _ x hx y (hsub hy) hyn

/-- 可乘函数在族上的值。 -/
lemma map_biUnion_eq_prod {Φ : Finset α → R} (h0 : Φ ∅ = 1)
    (hΦ : ∀ 𝒜 ℬ, Far r 𝒜 ℬ → Φ (𝒜 ∪ ℬ) = Φ 𝒜 * Φ ℬ) (𝒦 : Finset (Finset α))
    (hf : ∀ 𝒜 ∈ 𝒦, ∀ ℬ ∈ 𝒦, 𝒜 ≠ ℬ → Far r 𝒜 ℬ) :
    Φ (𝒦.biUnion id) = ∏ 𝒜 ∈ 𝒦, Φ 𝒜 := by
  induction 𝒦 using Finset.induction_on with
  | empty => simpa using h0
  | insert 𝒜 𝒦 hn ih =>
    rw [biUnion_insert, prod_insert hn, ← ih fun ℬ hℬ 𝒞 h𝒞 => hf ℬ (mem_insert_of_mem hℬ) 𝒞
      (mem_insert_of_mem h𝒞)]
    refine hΦ _ _ fun a ha b hb => ?_
    obtain ⟨ℬ, hℬ, hbℬ⟩ := mem_biUnion.1 hb
    exact hf 𝒜 (mem_insert_self _ _) ℬ (mem_insert_of_mem hℬ) (fun h => hn (h ▸ hℬ)) a ha b hbℬ

/-- **按连通分支分解。** -/
theorem sum_powerset_eq_sum_clusters (hs : ∀ x y, r x y → r y x)
    {Φ : Finset α → R} (h0 : Φ ∅ = 1) (hΦ : ∀ 𝒜 ℬ, Far r 𝒜 ℬ → Φ (𝒜 ∪ ℬ) = Φ 𝒜 * Φ ℬ)
    (S : Finset α) (h : Finset α → R) : ∑ 𝒞 ∈ S.powerset, h 𝒞 * Φ 𝒞 =
      ∑ 𝒦 ∈ clusters r S, h (𝒦.biUnion id) * ∏ 𝒜 ∈ 𝒦, Φ 𝒜 := by
  refine sum_nbij' (fun 𝒞 => 𝒞.image (comp r 𝒞)) (fun 𝒦 => 𝒦.biUnion id) ?_ ?_ ?_ ?_ ?_
  · intro 𝒞 h𝒞
    have hCS := mem_powerset.1 h𝒞
    refine mem_clusters.2 ⟨fun 𝒜 h𝒜 => ?_, fun 𝒜 h𝒜 => ?_, fun 𝒜 h𝒜 ℬ hℬ hne => ?_⟩
    · obtain ⟨a, _, rfl⟩ := mem_image.1 h𝒜
      exact (comp_subset _ _).trans hCS
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 h𝒜
      exact conn_comp hs ha
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 h𝒜
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hℬ
      exact comp_far hs ha hb hne
  · intro 𝒦 h𝒦
    exact mem_powerset.2 (biUnion_subset.2 (mem_clusters.1 h𝒦).1)
  · intro 𝒞 _
    ext x
    simp only [mem_biUnion, mem_image, id]
    constructor
    · rintro ⟨_, ⟨a, _, rfl⟩, hx⟩; exact comp_subset _ _ hx
    · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, mem_comp_self hx⟩
  · intro 𝒦 h𝒦
    obtain ⟨-, hc, hf⟩ := mem_clusters.1 h𝒦
    ext 𝒜
    simp only [mem_image, mem_biUnion, id]
    constructor
    · rintro ⟨a, ⟨ℬ, hℬ, ha⟩, rfl⟩
      rwa [comp_biUnion hc hf hℬ ha]
    · intro h𝒜
      obtain ⟨a, ha⟩ := (hc 𝒜 h𝒜).1
      exact ⟨a, ⟨𝒜, h𝒜, ha⟩, comp_biUnion hc hf h𝒜 ha⟩
  · intro 𝒞 h𝒞
    have h𝒦 : ∀ 𝒜 ∈ 𝒞.image (comp r 𝒞), ∀ ℬ ∈ 𝒞.image (comp r 𝒞), 𝒜 ≠ ℬ → Far r 𝒜 ℬ := by
      intro 𝒜 h𝒜 ℬ hℬ hne
      obtain ⟨a, ha, rfl⟩ := mem_image.1 h𝒜
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hℬ
      exact comp_far hs ha hb hne
    have hU : (𝒞.image (comp r 𝒞)).biUnion id = 𝒞 := by
      ext x
      simp only [mem_biUnion, mem_image, id]
      constructor
      · rintro ⟨_, ⟨a, _, rfl⟩, hx⟩; exact comp_subset _ _ hx
      · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, mem_comp_self hx⟩
    rw [← map_biUnion_eq_prod h0 hΦ _ h𝒦, hU]

/-- 两两相容。 -/
def PW {β κ : Type*} (ok : κ → κ → Prop) (u : β → κ) (𝒦 : Finset β) : Prop :=
  ∀ b ∈ 𝒦, ∀ b' ∈ 𝒦, b ≠ b' → ok (u b) (u b')

/-- **按支集归并。** 对象 `b ∈ B` 有支集 `u b`；相容性 `ok` 只看支集，且支集相同的两个不同对象不相容。
则相容对象族的和等于相容支集族上归并后的和。 -/
theorem sum_regroup {β κ : Type*} [DecidableEq β] [DecidableEq κ] (B : Finset β) (u : β → κ) (ok : κ → κ → Prop)
    (hok : ∀ k, ¬ ok k k) (g : β → R) (h : Finset κ → R) :
    ∑ 𝒦 ∈ B.powerset.filter (PW ok u),
        h (𝒦.image u) * ∏ b ∈ 𝒦, g b =
      ∑ 𝒴 ∈ (B.image u).powerset.filter (PW ok id),
        h 𝒴 * ∏ y ∈ 𝒴, ∑ b ∈ B.filter (fun b => u b = y), g b := by
  simp only [prod_sum, mul_sum]
  rw [sum_sigma']
  have hinj : ∀ 𝒦 ∈ B.powerset.filter (PW ok u),
      ∀ b ∈ 𝒦, ∀ b' ∈ 𝒦, u b = u b' → b = b' := by
    intro 𝒦 h𝒦 b hb b' hb' he
    by_contra hne
    have := (mem_filter.1 h𝒦).2 b hb b' hb' hne
    rw [he] at this
    exact hok _ this
  symm
  refine sum_bij (fun (p : Σ 𝒴 : Finset κ, ∀ y ∈ 𝒴, β) _ => p.1.attach.image fun y => p.2 y.1 y.2)
    ?_ ?_ ?_ ?_
  · rintro ⟨𝒴, p⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset, mem_pi] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    refine mem_filter.2 ⟨mem_powerset.2 fun b hb => ?_, fun b hb b' hb' hne => ?_⟩
    · obtain ⟨y, _, rfl⟩ := mem_image.1 hb
      exact (h3 y.1 y.2).1
    · obtain ⟨y, _, rfl⟩ := mem_image.1 hb
      obtain ⟨y', _, rfl⟩ := mem_image.1 hb'
      rw [(h3 y.1 y.2).2, (h3 y'.1 y'.2).2]
      refine h2 _ y.2 _ y'.2 fun he => hne ?_
      have : y = y' := Subtype.ext he
      rw [this]
  · rintro ⟨𝒴, p⟩ hp ⟨𝒴', p'⟩ hp' he
    simp only [mem_sigma, mem_filter, mem_powerset, mem_pi] at hp hp'
    have hu : ∀ {𝒴 : Finset κ} {p : ∀ y ∈ 𝒴, β}, (∀ y hy, p y hy ∈ B ∧ u (p y hy) = y) →
        (𝒴.attach.image fun y => p y.1 y.2).image u = 𝒴 := by
      intro 𝒴 p h
      ext y
      simp only [mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; rwa [(h y' hy').2]
      · exact fun hy => ⟨_, ⟨y, hy, rfl⟩, (h y hy).2⟩
    have h𝒴 : 𝒴 = 𝒴' := by
      have h1 := congrArg (Finset.image u) he
      rwa [hu hp.2, hu hp'.2] at h1
    subst h𝒴
    congr 1
    funext y hy
    have h1 : p y hy ∈ 𝒴.attach.image fun y => p' y.1 y.2 := by
      have : p y hy ∈ 𝒴.attach.image fun y => p y.1 y.2 :=
        mem_image.2 ⟨⟨y, hy⟩, mem_attach _ _, rfl⟩
      exact he ▸ this
    obtain ⟨y', _, h2⟩ := mem_image.1 h1
    have h3 : y'.1 = y := by
      rw [← (hp'.2 y'.1 y'.2).2, h2, (hp.2 y hy).2]
    obtain ⟨y', hy'⟩ := y'
    subst h3
    exact h2.symm
  · intro 𝒦 h𝒦
    have hi := hinj 𝒦 h𝒦
    obtain ⟨h1, h2⟩ := mem_filter.1 h𝒦
    have hex : ∀ y ∈ 𝒦.image u, ∃ b ∈ 𝒦, u b = y := fun y hy => mem_image.1 hy
    choose p hp1 hp2 using hex
    refine ⟨⟨𝒦.image u, p⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_filter, mem_powerset, mem_pi]
      refine ⟨⟨image_subset_image (mem_powerset.1 h1), fun y hy y' hy' hne => ?_⟩,
        fun y hy => ⟨mem_powerset.1 h1 (hp1 y hy), hp2 y hy⟩⟩
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
      obtain ⟨b', hb', rfl⟩ := mem_image.1 hy'
      exact h2 b hb b' hb' fun h => hne (h ▸ rfl)
    · ext b
      simp only [mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hp1 y (mem_image.2 hy)
      · intro hb
        exact ⟨u b, ⟨b, hb, rfl⟩, hi _ (hp1 _ _) _ hb (hp2 _ _)⟩
  · rintro ⟨𝒴, p⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset, mem_pi] at hp
    have h1 : (𝒴.attach.image fun y => p y.1 y.2).image u = 𝒴 := by
      ext y
      simp only [mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; rwa [(hp.2 y' hy').2]
      · exact fun hy => ⟨_, ⟨y, hy, rfl⟩, (hp.2 y hy).2⟩
    simp only
    rw [h1, prod_image]
    intro y _ y' _ he
    apply Subtype.ext
    rw [← (hp.2 y.1 y.2).2, ← (hp.2 y'.1 y'.2).2]
    exact congrArg u he

end

end Cluster

end ConformalPhi4
