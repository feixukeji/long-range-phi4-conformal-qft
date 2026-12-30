/-
体（无穷体积）的一步：几何、小集、数值界的局部性。为引理 15.6 作准备。
-/
import ConformalPhi4.LocalStep
import ConformalPhi4.Num155

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Step

open Polymer Cluster Extraction Reblock ActBound

open Classical in
/-- 数值界的局部性。 -/
theorem kNew_local {ι : Type*} {T : ι → ι → Prop} {q q' : ι → ι} {Λ Λ' Fz Fz' Um Um' : Finset ι}
    {Sm Sm' : Finset (Finset ι)} {Z : Finset ι} (h : AgreeG q q' Λ Λ' Sm Sm' Z)
    (hF : ∀ x ∈ Λ, q x ∈ Z → (x ∈ Fz ↔ x ∈ Fz')) (hU : ∀ x ∈ Λ, q x ∈ Z → (x ∈ Um ↔ x ∈ Um'))
    (hN : ∀ l ∈ Z, l ∈ Um.image q ↔ l ∈ Um'.image q') (C p ρ : ℝ) (k : Finset ι → ℝ) :
    kNew T q Λ Fz Um Sm C p ρ k Z = kNew T q' Λ' Fz' Um' Sm' C p ρ k Z := by
  -- 第一次归并
  have h1 : ∀ Y ⊆ Z, s1 T q Λ Fz Um C p k Y = s1 T q' Λ' Fz' Um' C p k Y := by
    intro Y hY
    have hm := h.mono hY
    refine act_local hm.obj₁ hm.cl_eq fun 𝒞 h1 h2 h3 h4 => ?_
    have hL : ∀ X ∈ 𝒞.toLeft, ∀ x ∈ X, x ∈ Λ ∧ q x ∈ Z := fun X hX x hx => by
      have h5 := h1 (mem_toLeft.1 hX)
      simp only [inl_mem_disjSum, mem_polys] at h5
      exact ⟨h5.1 hx, hY (h3 _ (mem_toLeft.1 hX) (mem_image_of_mem q hx))⟩
    have hR : ∀ i ∈ 𝒞.toRight, i ∈ Λ ∧ q i ∈ Z := fun i hi => by
      have h5 := h1 (mem_toRight.1 hi)
      simp only [inr_mem_disjSum] at h5
      exact ⟨h5, hY (h3 _ (mem_toRight.1 hi) (mem_singleton_self _))⟩
    have hV : V₁ T Um 𝒞 ↔ V₁ T Um' 𝒞 := by
      refine and_congr_right fun _ => ⟨fun h5 i hi => ?_, fun h5 i hi => ?_⟩
      · exact (hU i (hR i hi).1 (hR i hi).2).1 (h5 hi)
      · exact (hU i (hR i hi).1 (hR i hi).2).2 (h5 hi)
    rw [if_congr hV rfl rfl]
    split_ifs
    · refine prod_congr rfl fun a ha => ?_
      rcases a with X | i
      · simp only [w1, Sum.elim_inl]
        have h6 : X \ Fz = X \ Fz' := by
          ext x
          simp only [mem_sdiff]
          exact and_congr_right fun hx => by
            obtain ⟨h7, h8⟩ := hL X (mem_toLeft.2 ha) x hx
            rw [hF x h7 h8]
        rw [h6]
      · simp only [w1, Sum.elim_inr]
        obtain ⟨h7, h8⟩ := hR i (mem_toRight.2 ha)
        rw [if_congr (hU i h7 h8) rfl rfl]
    · rfl
  have h2 : ∀ Y ⊆ Z, jn T Sm ρ Y = jn T Sm' ρ Y := fun Y hY =>
    act_local (fun W => and_congr_left fun hW => h.small W (hW.trans hY)) (fun _ _ _ => rfl)
      fun _ _ _ _ _ => rfl
  have h3 : ∀ Y ⊆ Z, s2 T q Λ Fz Um Sm C p ρ k Y = s2 T q' Λ' Fz' Um' Sm' C p ρ k Y := by
    intro Y hY
    refine act_local (h.mono hY).obj₂ (fun _ _ _ => rfl) fun 𝒞 _ _ h4 _ => ?_
    split_ifs
    · refine prod_congr rfl fun a ha => ?_
      rcases a with X | W
      · have h5 : X ⊆ Z := (h4 _ ha).trans hY
        simp only [Sum.elim_inl, h1 X h5, h2 X h5]
      · rfl
    · rfl
  rw [kNew, kNew]
  have h5 : Z ∩ Um.image q = Z ∩ Um'.image q' := by
    ext l; simp only [mem_inter]; exact and_congr_right fun hl => hN l hl
  rw [h5]
  congr 1
  unfold s3 nact
  refine act_local (s := cl (id : ι → ι)) (s' := cl (id : ι → ι)) h.obj₃ (fun _ _ _ => rfl)
    fun 𝒞 _ _ h4 _ => ?_
  have h7 : ∀ l ∈ 𝒞.toRight, l ∈ Z := fun l hl => by
    have := h4 _ (mem_toRight.1 hl)
    simpa only [cl, Sum.elim_inr, singleton_subset_iff, id] using this
  have hV : V₁ T (Um.image q) 𝒞 ↔ V₁ T (Um'.image q') 𝒞 := by
    refine and_congr_right fun _ => ⟨fun h6 l hl => (hN l (h7 l hl)).1 (h6 hl),
      fun h6 l hl => (hN l (h7 l hl)).2 (h6 hl)⟩
  rw [if_congr hV rfl rfl]
  split_ifs
  · refine prod_congr rfl fun a ha => ?_
    rcases a with X | l
    · have h5 : X ⊆ Z := by
        have := h4 _ ha
        simpa only [cl, Sum.elim_inl, image_id] using this
      simp only [Sum.elim_inl, h3 X h5]
    · simp only [Sum.elim_inr]
      rw [if_congr (hN l (h7 l (mem_toRight.2 ha))) rfl rfl]
  · rfl

end Step

namespace Tiling

open Step ConformalPhi4.Lattice Cluster Extraction ActBound

open Classical in
section

variable {L : ℕ}

/-- `A` 中各块的子块。 -/
noncomputable def kids (L : ℕ) (A : Finset Blk) : Finset Blk :=
  A.biUnion fun l => ((box (fun k => L * l.pos k) L).filter fun b => par L b = l.pos).image
    (Blk.mk (l.lev - 1))

lemma levels_empty (hodd : Odd L) (hL : 180 ≤ L) : Levels L (fun _ => ∅) :=
  ⟨hodd, hL, fun _ _ h => absurd h (notMem_empty _)⟩

lemma mem_kids (hodd : Odd L) {i : ℕ} {A : Finset Blk} (hA : ∀ l ∈ A, l.lev = i + 1) {x : Blk} :
    x ∈ kids L A ↔ up (L := L) x ∈ A := by
  simp only [kids, mem_biUnion, mem_image, mem_filter]
  constructor
  · rintro ⟨l, hl, b, ⟨_, hb⟩, rfl⟩
    have h1 := hA l hl
    have : up (L := L) ⟨l.lev - 1, b⟩ = l := Blk.ext (by simp [up, h1]) hb
    rwa [this]
  · intro hx
    refine ⟨_, hx, x.pos, ⟨mem_box.2 fun k => ?_, rfl⟩, rfl⟩
    have h1 := par_bound hodd (x.pos k)
    have h2 : (up (L := L) x).pos k = (x.pos k + (L : ℤ) / 2) / L := rfl
    rw [h2]
    have h3 := abs_nonneg (x.pos k - L * ((x.pos k + (L : ℤ) / 2) / L))
    linarith

lemma image_kids (hodd : Odd L) {i : ℕ} {A : Finset Blk} (hA : ∀ l ∈ A, l.lev = i + 1) :
    (kids L A).image (up (L := L)) = A := by
  ext l
  constructor
  · intro hl
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
    exact (mem_kids hodd hA).1 hx
  · intro hl
    have h1 : up (L := L) ⟨i, fun k => L * l.pos k⟩ = l :=
      Blk.ext (by simp [up, hA l hl]) (par_mul hodd.pos l.pos)
    exact mem_image.2 ⟨_, (mem_kids hodd hA).2 (by rw [h1]; exact hl), h1⟩

/-- 体的一步的几何。 -/
theorem geomB (hodd : Odd L) (hL : 180 ≤ L) {i : ℕ} {A : Finset Blk}
    (hA : ∀ l ∈ A, l.lev = i + 1) :
    Geom (Tch L) (up (L := L)) (kids L A) ∅ (kids L A) (Dg L) where
  refl := tch_refl hodd.pos
  symm := fun _ _ => tch_symm
  map := fun x y => tch_mono (sub_up hodd x) (sub_up hodd y)
  fz_sub := empty_subset _
  u_sub := subset_rfl
  fz_u := disjoint_empty_left _
  fix := fun _ hx hn => absurd hx hn
  sep := fun _ hx hn => absurd hx hn
  far := fun _ hx => absurd hx (notMem_empty _)
  deg_nonneg := Nat.cast_nonneg _
  deg := by
    rw [image_kids hodd hA, sdiff_empty]
    intro x hx
    have h1 := card_tch_le (levels_empty hodd hL) (i := i) (x := x) (Or.inr (hA x hx))
      (S := A.filter (Tch L x)) fun y hy =>
        ⟨Or.inr (hA y (mem_filter.1 hy).1), (mem_filter.1 hy).2⟩
    have h2 : 2 * (2 * L + 1) ^ 3 ≤ Dg L := Nat.le_add_right _ _
    exact_mod_cast h1.trans h2
  fib := by
    rw [image_kids hodd hA]
    intro n hn
    have h1 := card_tch_le (levels_empty hodd hL) (i := i) (x := n) (Or.inr (hA n hn))
      (S := (kids L A).filter fun x => up (L := L) x = n) fun y hy => by
        obtain ⟨_, h3⟩ := mem_filter.1 hy
        have h4 := hA n hn
        refine ⟨Or.inl ?_, ?_⟩
        · rw [← h3] at h4; simpa [up] using h4
        · rw [← h3]
          exact tch_mono (sub_up hodd y) (sub_refl y) (tch_refl hodd.pos y)
    have h2 : 2 * (2 * L + 1) ^ 3 ≤ Dg L := Nat.le_add_right _ _
    exact_mod_cast h1.trans h2

/-- `A` 中的小集：接触连通，至多 8 块。 -/
noncomputable def SmA (L : ℕ) (A : Finset Blk) : Finset (Finset Blk) :=
  A.powerset.filter fun W => Conn (Tch L) W ∧ W.card ≤ 8

lemma mem_SmA {A W : Finset Blk} : W ∈ SmA L A ↔ W ⊆ A ∧ Conn (Tch L) W ∧ W.card ≤ 8 := by
  rw [SmA, mem_filter, mem_powerset]

/-- 同一层的连通小集的直径。 -/
lemma small_near (hL : 0 < L) {W : Finset Blk} (hc : Conn (Tch L) W) (h8 : W.card ≤ 8) {i : ℕ}
    (hW : ∀ x ∈ W, x.lev = i) {x y : Blk} (hx : x ∈ W) (hy : y ∈ W) (k : Fin 3) :
    |y.pos k - x.pos k| ≤ 14 := by
  obtain ⟨l, h1, h2, h3⟩ := Walk.exists_walk (T := Tch L) (fun _ _ => tch_symm) hc
  have h4 : (l.map Blk.pos).IsChain Touch := by
    rw [List.isChain_map]
    refine h1.imp_of_mem_imp fun a b ha hb hab => ?_
    have h5 : a = ⟨i, a.pos⟩ := Blk.ext (hW a ((h2 a).1 ha)) rfl
    have h6 : b = ⟨i, b.pos⟩ := Blk.ext (hW b ((h2 b).1 hb)) rfl
    rw [h5, h6] at hab
    exact (tch_same hL i _ _).1 hab
  have h5 := chain_near _ h4 y.pos (List.mem_map_of_mem ((h2 y).2 hy)) x.pos
    (List.mem_map_of_mem ((h2 x).2 hx)) k
  rw [List.length_map] at h5
  have h6 : (l.length : ℤ) ≤ 15 := by exact_mod_cast (by omega : l.length ≤ 15)
  linarith

/-- 含 `x` 的小集的个数。 -/
lemma card_small_le (hL : 0 < L) {i : ℕ} {S : Finset (Finset Blk)} {x : Blk}
    (hS : ∀ W ∈ S, Conn (Tch L) W ∧ W.card ≤ 8 ∧ (∀ y ∈ W, y.lev = i) ∧ x ∈ W) :
    S.card ≤ 2 ^ (2 * 14 + 1) ^ 3 := by
  have h1 : S ⊆ ((box x.pos 14).image (Blk.mk i)).powerset := by
    intro W hW
    obtain ⟨h2, h3, h4, h5⟩ := hS W hW
    refine mem_powerset.2 fun y hy => ?_
    have h6 : y = ⟨i, y.pos⟩ := Blk.ext (h4 y hy) rfl
    rw [h6]
    exact mem_image_of_mem _ (mem_box.2 fun k => small_near hL h2 h3 h4 h5 hy k)
  refine (card_le_card h1).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by norm_num) (card_image_le.trans (card_box _ _).le)

lemma card_SmA_le (hL : 0 < L) {i : ℕ} {A : Finset Blk} (hA : ∀ l ∈ A, l.lev = i) (x : Blk) :
    (((SmA L A).filter fun W => x ∈ W).card : ℝ) ≤ Dg L := by
  have h1 := card_small_le hL (i := i) (x := x) (S := (SmA L A).filter fun W => x ∈ W) fun W hW => by
    obtain ⟨h2, h3⟩ := mem_filter.1 hW
    obtain ⟨h4, h5, h6⟩ := mem_SmA.1 h2
    exact ⟨h5, h6, fun y hy => hA y (h4 hy), h3⟩
  have h2 : 2 ^ (2 * 14 + 1) ^ 3 ≤ Dg L := Nat.le_add_left _ _
  exact_mod_cast h1.trans h2

/-- `Z` 的邻域，包含一切与 `Z` 相交的小集。 -/
noncomputable def nb (Z : Finset Blk) : Finset Blk :=
  Z.biUnion fun l => (box l.pos 14).image (Blk.mk l.lev)

lemma nb_lev {i : ℕ} {Z : Finset Blk} (hZ : ∀ l ∈ Z, l.lev = i) : ∀ l ∈ nb Z, l.lev = i := by
  intro l hl
  obtain ⟨z, hz, hl⟩ := mem_biUnion.1 hl
  obtain ⟨a, _, rfl⟩ := mem_image.1 hl
  exact hZ z hz

lemma self_nb (Z : Finset Blk) : Z ⊆ nb Z := fun l hl =>
  mem_biUnion.2 ⟨l, hl, mem_image.2 ⟨l.pos, mem_box.2 fun k => by simp, rfl⟩⟩

lemma small_nb (hL : 0 < L) {i : ℕ} {Z W : Finset Blk} (hW : ∀ y ∈ W, y.lev = i)
    (hc : Conn (Tch L) W) (h8 : W.card ≤ 8) {l : Blk} (hlW : l ∈ W) (hlZ : l ∈ Z) : W ⊆ nb Z := by
  intro y hy
  refine mem_biUnion.2 ⟨l, hlZ, mem_image.2 ⟨y.pos, mem_box.2 fun k =>
    small_near hL hc h8 hW hlW hy k, Blk.ext ?_ rfl⟩⟩
  rw [hW l hlW, hW y hy]

end

end Tiling

end ConformalPhi4
