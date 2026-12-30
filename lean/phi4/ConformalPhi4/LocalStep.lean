/-
局部性：一步之后在 `Z` 上的活动度只依赖 `Z` 中的数据（命题 15.5 证明中的 (iii)，即 (I1)）。

`Agree` 列出两组数据在 `Z` 上一致的含义；结论 `Knew_local`、`kNew_local`。
-/
import ConformalPhi4.FunBound

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Step

open Polymer Cluster Extraction Reblock ActBound

open Classical in
section

variable {ι : Type*}

/-- 归并活动度的局部性。 -/
lemma act_local {α M : Type*} [DecidableEq α] [CommRing M] {T : ι → ι → Prop} {s s' : α → Finset ι}
    {S S' : Finset α} {Φ Φ' : Finset α → M} {Z : Finset ι}
    (h1 : ∀ a, (a ∈ S ∧ s a ⊆ Z) ↔ (a ∈ S' ∧ s' a ⊆ Z)) (h2 : ∀ a ∈ S, s a ⊆ Z → s a = s' a)
    (h3 : ∀ 𝒞 ⊆ S, 𝒞 ⊆ S' → (∀ a ∈ 𝒞, s a ⊆ Z) → supp s 𝒞 = Z → Φ 𝒞 = Φ' 𝒞) :
    act T s S Φ Z = act T s' S' Φ' Z := by
  have hsub : ∀ {s : α → Finset ι} {𝒞 : Finset α}, supp s 𝒞 = Z → ∀ a ∈ 𝒞, s a ⊆ Z :=
    fun {s 𝒞} h a ha => h ▸ subset_biUnion_of_mem s ha
  have hsupp : ∀ 𝒞 : Finset α, (∀ a ∈ 𝒞, s a = s' a) → supp s 𝒞 = supp s' 𝒞 := fun 𝒞 h =>
    biUnion_congr rfl h
  have hconn : ∀ 𝒞 : Finset α, (∀ a ∈ 𝒞, s a = s' a) → Conn (tch T s) 𝒞 → Conn (tch T s') 𝒞 := by
    intro 𝒞 h hc
    refine conn_congr (fun a ha b hb _ ht => ?_) hc
    rcases ht with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr (by rwa [← h a ha, ← h b hb])
  refine sum_congr ?_ fun 𝒞 h𝒞 => ?_
  · ext 𝒞
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨h4, h5⟩, h6⟩
      have h7 : ∀ a ∈ 𝒞, s a = s' a := fun a ha => h2 a (h4 ha) (hsub h6 a ha)
      exact ⟨⟨fun a ha => ((h1 a).1 ⟨h4 ha, hsub h6 a ha⟩).1, hconn 𝒞 h7 h5⟩, hsupp 𝒞 h7 ▸ h6⟩
    · rintro ⟨⟨h4, h5⟩, h6⟩
      have h8 : ∀ a ∈ 𝒞, a ∈ S ∧ s a ⊆ Z := fun a ha => (h1 a).2 ⟨h4 ha, hsub h6 a ha⟩
      have h7 : ∀ a ∈ 𝒞, s a = s' a := fun a ha => h2 a (h8 a ha).1 (h8 a ha).2
      refine ⟨⟨fun a ha => (h8 a ha).1, ?_⟩, by rw [hsupp 𝒞 h7]; exact h6⟩
      refine conn_congr (fun a ha b hb _ ht => ?_) h5
      rcases ht with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr (by rwa [h7 a ha, h7 b hb])
  · simp only [mem_filter, mem_powerset] at h𝒞
    obtain ⟨⟨h4, _⟩, h6⟩ := h𝒞
    have h8 : ∀ a ∈ 𝒞, a ∈ S ∧ s a ⊆ Z := fun a ha => (h1 a).2 ⟨h4 ha, hsub h6 a ha⟩
    have h7 : ∀ a ∈ 𝒞, s a = s' a := fun a ha => h2 a (h8 a ha).1 (h8 a ha).2
    exact h3 𝒞 (fun a ha => (h8 a ha).1) h4 (fun a ha => (h8 a ha).2) (by rw [hsupp 𝒞 h7]; exact h6)

/-- 两组几何数据在 `Z` 上一致。 -/
structure AgreeG (q q' : ι → ι) (Λ Λ' : Finset ι) (Sm Sm' : Finset (Finset ι)) (Z : Finset ι) :
    Prop where
  sub : Z ⊆ Λ.image q
  sub' : Z ⊆ Λ'.image q'
  mem : ∀ x, (x ∈ Λ ∧ q x ∈ Z) ↔ (x ∈ Λ' ∧ q' x ∈ Z)
  q_eq : ∀ x ∈ Λ, q x ∈ Z → q x = q' x
  small : ∀ W ⊆ Z, W ∈ Sm ↔ W ∈ Sm'

variable {T : ι → ι → Prop} {q q' : ι → ι} {Λ Λ' : Finset ι} {Sm Sm' : Finset (Finset ι)}
  {Z : Finset ι}

lemma AgreeG.mono (h : AgreeG q q' Λ Λ' Sm Sm' Z) {Y : Finset ι} (hY : Y ⊆ Z) :
    AgreeG q q' Λ Λ' Sm Sm' Y where
  sub := hY.trans h.sub
  sub' := hY.trans h.sub'
  mem := fun x => by
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := h.q_eq x h1 (hY h2)
      exact ⟨((h.mem x).1 ⟨h1, hY h2⟩).1, h3 ▸ h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := (h.mem x).2 ⟨h1, hY h2⟩
      have h4 := h.q_eq x h3.1 h3.2
      exact ⟨h3.1, h4 ▸ h2⟩
  q_eq := fun x hx h1 => h.q_eq x hx (hY h1)
  small := fun W hW => h.small W (hW.trans hY)

lemma AgreeG.obj₁ (h : AgreeG q q' Λ Λ' Sm Sm' Z) (a : Finset ι ⊕ ι) :
    (a ∈ (polys Λ).disjSum Λ ∧ cl q a ⊆ Z) ↔ (a ∈ (polys Λ').disjSum Λ' ∧ cl q' a ⊆ Z) := by
  rcases a with X | i
  · simp only [inl_mem_disjSum, mem_polys, cl, Sum.elim_inl]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : ∀ x ∈ X, x ∈ Λ' ∧ q' x ∈ Z := fun x hx =>
        (h.mem x).1 ⟨h1 hx, h3 (mem_image_of_mem q hx)⟩
      exact ⟨⟨fun x hx => (h4 x hx).1, h2⟩, fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact (h4 x hx).2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : ∀ x ∈ X, x ∈ Λ ∧ q x ∈ Z := fun x hx =>
        (h.mem x).2 ⟨h1 hx, h3 (mem_image_of_mem q' hx)⟩
      exact ⟨⟨fun x hx => (h4 x hx).1, h2⟩, fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact (h4 x hx).2⟩
  · simp only [inr_mem_disjSum, cl, Sum.elim_inr, singleton_subset_iff]
    exact h.mem i

lemma AgreeG.cl_eq (h : AgreeG q q' Λ Λ' Sm Sm' Z) (a : Finset ι ⊕ ι)
    (ha : a ∈ (polys Λ).disjSum Λ) (haZ : cl q a ⊆ Z) : cl q a = cl q' a := by
  rcases a with X | i
  · simp only [inl_mem_disjSum, mem_polys] at ha
    simp only [cl, Sum.elim_inl] at haZ ⊢
    exact image_congr fun x hx => h.q_eq x (ha.1 hx) (haZ (mem_image_of_mem q hx))
  · simp only [inr_mem_disjSum] at ha
    simp only [cl, Sum.elim_inr, singleton_subset_iff] at haZ ⊢
    rw [h.q_eq i ha haZ]

lemma AgreeG.obj₂ (h : AgreeG q q' Λ Λ' Sm Sm' Z) (a : Finset ι ⊕ Finset ι) :
    (a ∈ (polys (Λ.image q)).disjSum Sm ∧ Sum.elim id id a ⊆ Z) ↔
      (a ∈ (polys (Λ'.image q')).disjSum Sm' ∧ Sum.elim id id a ⊆ Z) := by
  rcases a with Y | W
  · simp only [inl_mem_disjSum, mem_polys, Sum.elim_inl, id]
    exact ⟨fun h1 => ⟨⟨h1.2.trans h.sub', h1.1.2⟩, h1.2⟩, fun h1 => ⟨⟨h1.2.trans h.sub, h1.1.2⟩, h1.2⟩⟩
  · simp only [inr_mem_disjSum, Sum.elim_inr, id]
    exact and_congr_left fun h1 => h.small W h1

lemma AgreeG.obj₃ (h : AgreeG q q' Λ Λ' Sm Sm' Z) (a : Finset ι ⊕ ι) :
    (a ∈ (polys (Λ.image q)).disjSum (Λ.image q) ∧ cl id a ⊆ Z) ↔
      (a ∈ (polys (Λ'.image q')).disjSum (Λ'.image q') ∧ cl id a ⊆ Z) := by
  rcases a with Y | l
  · simp only [inl_mem_disjSum, mem_polys, cl, Sum.elim_inl, image_id]
    exact ⟨fun h1 => ⟨⟨h1.2.trans h.sub', h1.1.2⟩, h1.2⟩, fun h1 => ⟨⟨h1.2.trans h.sub, h1.1.2⟩, h1.2⟩⟩
  · simp only [inr_mem_disjSum, cl, Sum.elim_inr, singleton_subset_iff, id]
    exact ⟨fun h1 => ⟨h.sub' h1.2, h1.2⟩, fun h1 => ⟨h.sub h1.2, h1.2⟩⟩

lemma AgreeG.fiber (h : AgreeG q q' Λ Λ' Sm Sm' Z) {l : ι} (hl : l ∈ Z) :
    Λ.filter (fun i => q i = l) = Λ'.filter (fun i => q' i = l) := by
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨((h.mem x).1 ⟨h1, hl⟩).1, (h.q_eq x h1 hl).symm⟩
  · rintro ⟨h1, rfl⟩
    have h2 := (h.mem x).2 ⟨h1, hl⟩
    exact ⟨h2.1, h.q_eq x h2.1 h2.2⟩

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- 泛函数据在 `Z` 上一致（固定粗场）。 -/
structure AgreeF (q q' : ι → ι) (Λ Λ' : Finset ι) (Sm Sm' : Finset (Finset ι)) (Z : Finset ι)
    (𝔼 : R → ℝ) (𝔼' : R' → ℝ) (v v' : ι → ℝ) (K : Finset ι → R) (K' : Finset ι → R')
    (P : ι → R) (P' : ι → R') (f f' fi fi' : Finset ι → ι → ℝ) (v'' v''' cst cst' : ι → ℝ) :
    Prop where
  geo : AgreeG q q' Λ Λ' Sm Sm' Z
  v_eq : ∀ x ∈ Λ, q x ∈ Z → v x = v' x
  int : ∀ (𝒴 : Finset (Finset ι)) (𝒟 : Finset ι), (∀ Y ∈ 𝒴, ∀ x ∈ Y, x ∈ Λ ∧ q x ∈ Z) →
    (∀ x ∈ 𝒟, x ∈ Λ ∧ q x ∈ Z) →
    𝔼 ((∏ Y ∈ 𝒴, K Y) * ∏ i ∈ 𝒟, P i) = 𝔼' ((∏ Y ∈ 𝒴, K' Y) * ∏ i ∈ 𝒟, P' i)
  f_eq : ∀ W ⊆ Z, ∀ l ∈ Z, f W l = f' W l
  fi_eq : ∀ W ⊆ Z, ∀ l ∈ Z, fi W l = fi' W l
  new_eq : ∀ l ∈ Z, newW (vL q Λ v) f Sm l = newW (vL q' Λ' v') f' Sm' l
  v''_eq : ∀ l ∈ Z, v'' l = v''' l
  cst_eq : ∀ l ∈ Z, cst l = cst' l

variable {𝔼 : R → ℝ} {𝔼' : R' → ℝ} {v v' : ι → ℝ} {K : Finset ι → R} {K' : Finset ι → R'}
  {P : ι → R} {P' : ι → R'} {f f' fi fi' : Finset ι → ι → ℝ} {v'' v''' cst cst' : ι → ℝ}

lemma AgreeF.mono (h : AgreeF q q' Λ Λ' Sm Sm' Z 𝔼 𝔼' v v' K K' P P' f f' fi fi' v'' v''' cst cst')
    {Y : Finset ι} (hY : Y ⊆ Z) :
    AgreeF q q' Λ Λ' Sm Sm' Y 𝔼 𝔼' v v' K K' P P' f f' fi fi' v'' v''' cst cst' where
  geo := h.geo.mono hY
  v_eq := fun x hx h1 => h.v_eq x hx (hY h1)
  int := fun 𝒴 𝒟 h1 h2 => h.int 𝒴 𝒟 (fun X hX x hx => ⟨(h1 X hX x hx).1, hY (h1 X hX x hx).2⟩)
    fun x hx => ⟨(h2 x hx).1, hY (h2 x hx).2⟩
  f_eq := fun W hW l hl => h.f_eq W (hW.trans hY) l (hY hl)
  fi_eq := fun W hW l hl => h.fi_eq W (hW.trans hY) l (hY hl)
  new_eq := fun l hl => h.new_eq l (hY hl)
  v''_eq := fun l hl => h.v''_eq l (hY hl)
  cst_eq := fun l hl => h.cst_eq l (hY hl)

lemma AgreeF.vL_eq
    (h : AgreeF q q' Λ Λ' Sm Sm' Z 𝔼 𝔼' v v' K K' P P' f f' fi fi' v'' v''' cst cst')
    {l : ι} (hl : l ∈ Z) : vL q Λ v l = vL q' Λ' v' l := by
  rw [vL, vL, ← h.geo.fiber hl]
  refine prod_congr rfl fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  exact h.v_eq x h1 (h2 ▸ hl)

lemma AgreeF.𝒮_eq
    (h : AgreeF q q' Λ Λ' Sm Sm' Z 𝔼 𝔼' v v' K K' P P' f f' fi fi' v'' v''' cst cst') :
    𝒮 q T T Λ 𝔼 v K P Z = 𝒮 q' T T Λ' 𝔼' v' K' P' Z := by
  refine act_local h.geo.obj₁ h.geo.cl_eq fun 𝒞 h1 h2 h3 h4 => ?_
  have hocc : ∀ x ∈ occ 𝒞, x ∈ Λ ∧ q x ∈ Z := by
    intro x hx
    refine ⟨?_, h4 ▸ mem_supp_cl hx⟩
    rcases mem_union.1 hx with h5 | h5
    · obtain ⟨X, hX, hxX⟩ := mem_U.1 h5
      have := h1 (mem_toLeft.1 hX)
      simp only [inl_mem_disjSum, mem_polys] at this
      exact this.1 hxX
    · have := h1 (mem_toRight.1 h5)
      simpa only [inr_mem_disjSum] using this
  rw [wgt, wgt]
  by_cases hok : Ok T 𝒞
  swap
  · rw [if_neg hok, if_neg hok]
  rw [if_pos hok, if_pos hok]
  congr 1
  · exact h.int _ _ (fun Y hY x hx => hocc x (mem_union_left _ (mem_U.2 ⟨Y, hY, hx⟩)))
      fun x hx => hocc x (mem_union_right _ hx)
  · have h5 : supp (cl q') 𝒞 = Z := by
      rw [← h4]
      exact (biUnion_congr rfl fun a ha => h.geo.cl_eq a (h1 ha) (h3 a ha)).symm
    have h6 : units q Λ (supp (cl q) 𝒞) = units q' Λ' (supp (cl q') 𝒞) := by
      rw [h4, h5]
      ext x
      simp only [units, mem_filter]
      exact h.geo.mem x
    rw [← h6, wt, wt]
    refine prod_congr rfl fun x hx => ?_
    have h7 := mem_filter.1 (mem_sdiff.1 hx).1
    exact h.v_eq x h7.1 (h4 ▸ h7.2)

set_option maxHeartbeats 1000000 in
lemma AgreeF.K₂_eq
    (h : AgreeF q q' Λ Λ' Sm Sm' Z 𝔼 𝔼' v v' K K' P P' f f' fi fi' v'' v''' cst cst') :
    K₂ T q Λ Sm 𝔼 v K P f fi Z = K₂ T q' Λ' Sm' 𝔼' v' K' P' f' fi' Z := by
  refine act_local h.geo.obj₂ (fun _ _ _ => rfl) fun 𝒞 h1 h2 h3 h4 => ?_
  have hsub : ∀ {A : Finset ι}, A ⊆ supp (Sum.elim id id) 𝒞 → A ⊆ Z := fun hA => hA.trans h4.subset
  rw [term, term]
  by_cases hV : Valid T 𝒞
  swap
  · rw [if_neg hV, if_neg hV]
  rw [if_pos hV, if_pos hV]
  have hY : ∀ Y ∈ 𝒞.toLeft, Y ⊆ Z := fun Y hY => h3 _ (mem_toLeft.1 hY)
  have hW : ∀ W ∈ 𝒞.toRight, W ⊆ Z := fun W hW => h3 _ (mem_toRight.1 hW)
  congr 1
  · congr 1
    · exact prod_congr rfl fun l hl => h.new_eq l (hsub sdiff_subset hl)
    · refine prod_congr rfl fun Y hY' => ?_
      have hYZ := hY Y hY'
      have hm := h.mono hYZ
      rw [Kt, Kt, hm.𝒮_eq]
      congr 1
      have h5 : wt (vL q Λ v) Y = wt (vL q' Λ' v') Y := prod_congr rfl fun l hl => hm.vL_eq hl
      rw [h5]
      congr 1
      refine act_local (fun W => and_congr_left fun hW => hm.geo.small W hW) (fun _ _ _ => rfl)
        fun 𝒲 _ _ h6 _ => prod_congr rfl fun W hW => ?_
      congr 1
      exact prod_congr rfl fun l hl => hm.f_eq W (h6 W hW) l (h6 W hW hl)
  · refine prod_congr rfl fun W hW' => ?_
    congr 1
    exact prod_congr rfl fun l hl => h.fi_eq W (hW W hW') l (hW W hW' (mem_sdiff.1 hl).1)

set_option maxHeartbeats 1000000 in
/-- **(I1)**：一步之后的活动度的局部性。 -/
theorem Knew_local
    (h : AgreeF q q' Λ Λ' Sm Sm' Z 𝔼 𝔼' v v' K K' P P' f f' fi fi' v'' v''' cst cst') :
    Knew T q Λ Sm 𝔼 v K P f fi v'' cst Z = Knew T q' Λ' Sm' 𝔼' v' K' P' f' fi' v''' cst' Z := by
  rw [Knew, Knew, prod_congr rfl h.cst_eq]
  refine congrArg _ ?_
  unfold 𝒮
  refine act_local (s := cl (id : ι → ι)) (s' := cl (id : ι → ι)) h.geo.obj₃ (fun _ _ _ => rfl)
    fun 𝒞 h1 h2 h3 h4 => ?_
  rw [wgt, wgt]
  by_cases hok : Ok T 𝒞
  swap
  · rw [if_neg hok, if_neg hok]
  rw [if_pos hok, if_pos hok]
  have hl : ∀ l ∈ Z, cst l * v'' l = cst' l * v''' l := fun l hl => by
    rw [h.cst_eq l hl, h.v''_eq l hl]
  congr 1
  · simp only [id]
    congr 1
    · refine prod_congr rfl fun Y hY => (h.mono ?_).K₂_eq
      have := h3 _ (mem_toLeft.1 hY)
      simpa only [cl, Sum.elim_inl, image_id] using this
    · refine prod_congr rfl fun l hl' => ?_
      have : l ∈ Z := by
        have := h3 _ (mem_toRight.1 hl')
        simpa only [cl, Sum.elim_inr, singleton_subset_iff, id] using this
      rw [P₃, P₃, h.new_eq l this, hl l this]
  · have h5 : units id (Λ.image q) (supp (cl id) 𝒞) = units id (Λ'.image q') (supp (cl id) 𝒞) := by
      rw [h4]
      ext x
      simp only [units, mem_filter, id]
      exact ⟨fun h6 => ⟨h.geo.sub' h6.2, h6.2⟩, fun h6 => ⟨h.geo.sub h6.2, h6.2⟩⟩
    rw [← h5]
    refine prod_congr rfl fun l hl' => hl l ?_
    have h6 := (mem_filter.1 (mem_sdiff.1 hl').1).2
    rwa [h4] at h6

end

end Step

end ConformalPhi4
