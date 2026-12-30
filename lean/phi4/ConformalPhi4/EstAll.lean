/-
`Step.Est` 的全部字段由附录 B 推出：`Bulk.est`。
-/
import ConformalPhi4.EstOf

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ}

namespace Bulk

variable {F : Fld 𝔽 L} {B : Bulk F}
  {Λ Fz Um : Finset Blk} {q : Blk → Blk} {κ₀ cP R : ℝ} {Vo : Blk → 𝔽 → ℝ}
  {i D : ℕ} {S : Finset (B.N i).C} {K : Finset Blk → 𝔽 → ℝ} {k : Finset Blk → ℝ}

/-- 对象族的几何。 -/
lemma geo𝒞 {𝒞 : Finset (Finset Blk ⊕ Blk)} (h𝒞 : 𝒞 ⊆ (polys Λ).disjSum Λ) (hrefl : ∀ x, Tch L x x)
    (hV : V₁ (Tch L) Um 𝒞) :
    𝒞.toLeft ⊆ polys Λ ∧ (𝒞.toLeft : Set (Finset Blk)).PairwiseDisjoint id ∧ 𝒞.toRight ⊆ Um ∧
      Disjoint 𝒞.toRight (U 𝒞.toLeft) :=
  ⟨fun X hX => by simpa using h𝒞 (mem_toLeft.1 hX),
    fun X hX Y hY hne => apart_disjoint hrefl (hV.1.1 X hX Y hY hne), hV.2, hV.1.2⟩

lemma KS_PS (φ : 𝔽) (𝒴 : Finset (Finset Blk)) {𝒟 : Finset Blk} (h𝒟 : 𝒟 ⊆ Um) :
    (∏ X ∈ 𝒴, KS (B.N i) S K φ X) * ∏ x ∈ 𝒟, PS (B.N i) S Um B.V B.Vt φ x =
      fun ω => gg K B.V B.Vt 𝒴 𝒟 ((B.N i).fs S ω) φ := by
  funext ω
  rw [Pi.mul_apply, Finset.prod_apply, Finset.prod_apply, gg]
  congr 1
  exact prod_congr rfl fun x hx => by rw [PS, if_pos (h𝒟 hx)]

/-- 计数：占据的块与未占据的块。 -/
lemma card_occ (h : SD (B.N i) Λ Fz Um q S D) {O1 Q : Finset Blk} (hO : O1 ⊆ Um) (hQ : Q ⊆ Um)
    (hd : Disjoint O1 Q) (hq : ∀ x ∈ Q, ∃ y ∈ O1, q y = q x) : O1.card + Q.card ≤ D * O1.card := by
  rw [← card_union_of_disjoint hd]
  have h1 : O1 ∪ Q ⊆ (O1.image q).biUnion fun n => Um.filter fun x => q x = n := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact mem_biUnion.2 ⟨q x, mem_image_of_mem q hx, mem_filter.2 ⟨hO hx, rfl⟩⟩
    · obtain ⟨y, hy, hyx⟩ := hq x hx
      exact mem_biUnion.2 ⟨q x, hyx ▸ mem_image_of_mem q hy, mem_filter.2 ⟨hQ hx, rfl⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ D fun n hn => ?_).trans ?_)
  · exact h.fib n (image_subset_image hO hn)
  · rw [mul_comm]; exact Nat.mul_le_mul_left _ card_image_le

theorem fluct_bd (hE : B.Est κ₀ cP R) (h : SD (B.N i) Λ Fz Um q S D) (hL : 0 < L) (hcP : 0 ≤ cP)
    (hK : ∀ X ∈ polys Λ, F.Bd X (K X) (k X)) (hk : ∀ X, 0 ≤ k X)
    {𝒞 : Finset (Finset Blk ⊕ Blk)} (h𝒞 : 𝒞 ⊆ (polys Λ).disjSum Λ) (hV : V₁ (Tch L) Um 𝒞) :
    F.Bd (supp (cl q) 𝒞) (fun φ => wgt q (Tch L) Λ (𝔼 (B.N i)) (vS Um B.Vt Vo φ)
      (KS (B.N i) S K φ) (PS (B.N i) S Um B.V B.Vt φ) 𝒞)
      (∏ a ∈ 𝒞, w1 Fz Um (2 ^ D) cP k a) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo𝒞 h𝒞 (tch_refl hL) hV
  set 𝒴 := 𝒞.toLeft with h𝒴
  set 𝒟 := 𝒞.toRight with h𝒟
  set Z := supp (cl q) 𝒞 with hZ
  have hOeq : occ 𝒞 = U 𝒴 ∪ 𝒟 := rfl
  have hOZ : ∀ x ∈ U 𝒴 ∪ 𝒟, q x ∈ Z := fun x hx => mem_supp_cl (q := q) (hOeq ▸ hx)
  obtain ⟨_, hB⟩ := core h (hE.B1 i) hK hk B.nice_V B.nice_Vt hcP
    (fun x _ ζ φ f hf => hE.B4 x ζ φ f hf) g1 g2 g3 g4 hOZ
  set O := U 𝒴 ∪ 𝒟 with hO
  set Q := units q Λ Z \ occ 𝒞 with hQ
  have hOΛ : ∀ x ∈ O, x ∈ Λ := fun x hx => by
    rcases mem_union.1 hx with h1 | h1
    · obtain ⟨X, hX, hxX⟩ := mem_U.1 h1
      exact (mem_polys.1 (g1 hX)).1 hxX
    · exact h.um_sub (g3 h1)
  -- 未占据的块都在 `Um` 中，且与某个占据的块同属一个新块
  have hQ1 : ∀ x ∈ Q, x ∈ Um ∧ ∃ y ∈ O ∩ Um, q y = q x := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    have h5 : ∃ y ∈ O, q y = q x := by
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 h4
      rcases a with X | j
      · simp only [cl, Sum.elim_inl, mem_image] at hxa
        obtain ⟨y, hy, hyx⟩ := hxa
        exact ⟨y, mem_union_left _ (mem_U.2 ⟨X, mem_toLeft.2 ha, hy⟩), hyx⟩
      · simp only [cl, Sum.elim_inr, mem_singleton] at hxa
        exact ⟨j, mem_union_right _ (mem_toRight.2 ha), hxa.symm⟩
    obtain ⟨y, hy, hyx⟩ := h5
    have h6 : x ∈ Um := by
      by_contra h7
      have h8 := h.q_off x h3 h7
      by_cases h9 : y ∈ Um
      · exact h.sep x h3 h7 (mem_image.2 ⟨y, h9, by rw [hyx, h8]⟩)
      · rw [h.q_off y (hOΛ y hy) h9, h8] at hyx
        exact h2 (by rw [hOeq, ← hyx]; exact hy)
    refine ⟨h6, y, mem_inter.2 ⟨hy, ?_⟩, hyx⟩
    by_contra h9
    have h8 := h.q_off y (hOΛ y hy) h9
    exact h.sep y (hOΛ y hy) h9 (mem_image.2 ⟨x, h6, by rw [← hyx, h8]⟩)
  have hQU : Q ⊆ Um := fun x hx => (hQ1 x hx).1
  have hQZ : ∀ x ∈ Q, q x ∈ Z := fun x hx => by
    obtain ⟨_, y, hy, hyx⟩ := hQ1 x hx
    rw [← hyx]; exact hOZ y (mem_inter.1 hy).1
  have hfun : (fun φ => wgt q (Tch L) Λ (𝔼 (B.N i)) (vS Um B.Vt Vo φ) (KS (B.N i) S K φ)
      (PS (B.N i) S Um B.V B.Vt φ) 𝒞) =
      fun φ => (∫ ω, gg K B.V B.Vt 𝒴 𝒟 ((B.N i).fs S ω) φ ∂(B.N i).P) *
        ∏ x ∈ Q, Real.exp (-B.Vt x φ) := by
    funext φ
    rw [wgt, if_pos hV.1]
    have h1 := KS_PS (B := B) (i := i) (S := S) (K := K) φ 𝒴 g3
    rw [h1, 𝔼, wt]
    congr 1
    exact prod_congr rfl fun x hx => by rw [vS, if_pos (hQU hx)]
  rw [hfun]
  have hnQ : F.Nice Z fun φ => ∏ x ∈ Q, Real.exp (-B.Vt x φ) :=
    Nice.prod _ fun x hx => by
      have h1 := nice_up (B.nice_Vt x)
      rw [← h.q_um x (hQU hx)] at h1
      exact (h1.neg.exp).mono (singleton_subset_iff.2 (hQZ x hx))
  refine ⟨hB.1.mul hnQ, fun φ f hf => ?_⟩
  have hf' : ∀ x ∈ Q, F.p x f ≤ 1 := fun x hx =>
    (h.p_le (h.um_sub (hQU hx)) f).trans (hf _ (hQZ x hx))
  have hJQ : J (fun s : ℝ => ((∏ x ∈ Q, Real.exp (-B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 ≤ 2 ^ Q.card := by
    have h1 : ∀ x ∈ Q, D2at (fun s : ℝ => ((Real.exp (-B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 := fun x _ =>
      (B.nice_Vt x).neg.exp.d2 φ f 0
    have h2 := J_prod_le Q h1
    simp only [Complex.ofReal_prod]
    refine h2.trans ((prod_le_prod (fun _ _ => J_nonneg _ _) fun x hx =>
      hE.B3 x φ f (hf' x hx)).trans (le_of_eq (prod_const _)))
  have h1 := J_mul_le (hB.1.d2 φ f 0) (hnQ.d2 φ f 0)
  simp only [← Complex.ofReal_mul] at h1
  refine h1.trans ?_
  have hconst : (∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card * 2 ^ (O ∩ Um).card * 2 ^ Q.card ≤
      ∏ a ∈ 𝒞, w1 Fz Um (2 ^ D) cP k a := by
    rw [w1, prod_sum_elim]
    have h2 : ∏ x ∈ 𝒟, (if x ∈ Um then (2 : ℝ) ^ D * cP else 0) = (2 ^ D * cP) ^ 𝒟.card := by
      rw [← prod_const]; exact prod_congr rfl fun x hx => if_pos (g3 hx)
    rw [← h𝒴, ← h𝒟, h2, prod_mul_distrib, prod_pow_eq_pow_sum, mul_pow]
    have h3 : (O ∩ Um).card + Q.card ≤ D * (∑ X ∈ 𝒴, (X \ Fz).card + 𝒟.card) := by
      refine (card_occ h inter_subset_right hQU ?_ fun x hx => (hQ1 x hx).2).trans ?_
      · exact disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (hOeq ▸ (mem_inter.1 hx).1)
      · refine Nat.mul_le_mul_left _ ?_
        have h4 : O ∩ Um ⊆ (𝒴.biUnion fun X => X \ Fz) ∪ 𝒟 := by
          intro x hx
          obtain ⟨h5, h6⟩ := mem_inter.1 hx
          rcases mem_union.1 h5 with h7 | h7
          · obtain ⟨X, hX, hxX⟩ := mem_U.1 h7
            exact mem_union_left _ (mem_biUnion.2 ⟨X, hX, mem_sdiff.2 ⟨hxX, fun h8 =>
              disjoint_left.1 h.fz_u h8 h6⟩⟩)
          · exact mem_union_right _ h7
        exact (card_le_card h4).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right card_biUnion_le _))
    have h4 : (2 : ℝ) ^ (O ∩ Um).card * 2 ^ Q.card ≤
        (2 ^ D) ^ (∑ X ∈ 𝒴, (X \ Fz).card) * (2 ^ D) ^ 𝒟.card := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) h3
    have h5 : 0 ≤ (∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card :=
      mul_nonneg (prod_nonneg fun X _ => hk X) (pow_nonneg hcP _)
    calc _ = (∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card * (2 ^ (O ∩ Um).card * 2 ^ Q.card) := by ring
      _ ≤ (∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card *
          ((2 ^ D) ^ (∑ X ∈ 𝒴, (X \ Fz).card) * (2 ^ D) ^ 𝒟.card) := mul_le_mul_of_nonneg_left h4 h5
      _ = _ := by ring
  calc _ ≤ ((∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card * 2 ^ (O ∩ Um).card * ∏ x ∈ Z, F.G x φ) * 2 ^ Q.card :=
        mul_le_mul (hB.2 φ f hf) hJQ (J_nonneg _ _) ((J_nonneg _ _).trans (hB.2 φ f hf))
    _ = (∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card * 2 ^ (O ∩ Um).card * 2 ^ Q.card * ∏ x ∈ Z, F.G x φ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hconst (F.prod_G_nonneg _ _)

/-- **一步的全部单项估计。** -/
theorem est (hE : B.Est κ₀ cP R) (h : SD (B.N i) Λ Fz Um q S D) (hX : XD (L := L) Λ Um q)
    (hcP : 0 ≤ cP) (hR : 2 < R) (hK : ∀ X ∈ polys Λ, F.Bd X (K X) (k X)) (hk : ∀ X, 0 ≤ k X) :
    Step.Est F.Bd (Tch L) q Λ Fz Um (SmA L (Um.image q)) (𝔼 (B.N i)) (fun φ => vS Um B.Vt Vo φ)
      (fun φ => KS (B.N i) S K φ) (fun φ => PS (B.N i) S Um B.V B.Vt φ) B.fp B.fm
      (fun φ => B.vn (Um.image q) Vo φ) (B.cst (Um.image q)) (2 ^ D) cP (ρR R) k where
  fluct := fun 𝒞 h𝒞 hV _ => fluct_bd hE h hX.hL hcP hK hk h𝒞 hV
  noP := fun φ x _ hx => funext fun ω => by rw [PS, if_neg hx]; rfl
  extrPos := fun 𝒲 h𝒲 hne => extrPos hE hX hR h𝒲 hne
  extrNeg := fun 𝒲 h𝒲 hne A hA => extrNeg hE hX hR h𝒲 hne hA
  bdry := fun l hl => bdry hE hX hR hl
  noBdry := by
    intro φ l hl hln
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
    have hxU : x ∉ Um := fun h1 => hln (mem_image_of_mem q h1)
    have hqx := hX.q_off x hx hxU
    rw [hqx] at hln ⊢
    have h1 : (Λ.filter fun y => q y = x) = {x} := by
      ext y
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨h2, h3⟩
        by_cases h4 : y ∈ Um
        · exact absurd (mem_image.2 ⟨y, h4, h3⟩) hln
        · rwa [hX.q_off y h2 h4] at h3
      · rintro rfl; exact ⟨hx, hqx⟩
    have h2 : (SmA L (Um.image q)).filter (fun W => x ∈ W) = ∅ :=
      filter_eq_empty_iff.2 fun W hW hxW => hln ((mem_SmA.1 hW).1 hxW)
    rw [P₃, newW, h2, prod_empty, vL, h1, wt, prod_singleton, vS, if_neg hxU, cst, vn,
      if_neg hln, if_neg hln]
    ring
  cst_pos := fun l => by
    unfold cst; split_ifs
    · exact Real.exp_pos _
    · exact one_pos
  cst_ge := fun l hl => by
    rw [cst, if_pos hl]
    have h1 := (abs_le.1 (hE.B12 l)).1
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [← h2]; exact Real.exp_le_exp.2 h1
  cst_one := fun l _ hl => by rw [cst, if_neg hl]

end Bulk

end

end Flow

end ConformalPhi4
