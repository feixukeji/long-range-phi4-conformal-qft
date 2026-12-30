/-
**引理 9.7(b)**（`h` 范数）：分解与加权和。陈述见 `Ext97.lean` 的文件头。
-/
import ConformalPhi4.Ext97

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace Bulk

variable {B : Bulk F} {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R lam K₀ K₆ δ A M₁ n : ℝ} {i : ℕ} {w : Finset Blk → 𝔽 → ℝ} {ω : Finset Blk → ℝ}
  {Fr : Frame F (yv L Om x₀ i)}

attribute [local irreducible] Dg

/-- `𝓑w` 的数值界：坏的主项，加上小集的收缩部分。 -/
noncomputable def ωB (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (x₀ : Blk) (K₆ lam δ : ℝ) (i : ℕ)
    (ω : Finset Blk → ℝ) (Z : Finset Blk) : ℝ :=
  ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z),
      2 ^ (Z ∩ act Om (i + 1)).card * ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X) +
    ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z), C97 * K₆ * (lam ^ 2 * δ ^ 2) * ω X

/-- 锚块是新块的中心子块时，小集都在这个新块之内。 -/
lemma Sg_up (h : Levels L Om) (hmid : ∀ k, (yv L Om x₀ i).pos k = L * (up (L := L) (yv L Om x₀ i)).pos k)
    {X : Finset Blk} (hX : X ∈ Sg L Om x₀ i) : X.image (up (L := L)) = {up (L := L) (yv L Om x₀ i)} := by
  obtain ⟨_, h4, h5, h6, h7⟩ := mem_filter.1 hX
  refine eq_singleton_iff_unique_mem.2 ⟨mem_image_of_mem _ h4, fun z hz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  exact up_mid h.odd h.large (fun x hx => (mem_mg.1 (h5 hx)).1) h7 h6 h4 hmid hx

lemma Brest_eq (h : Levels L Om) (hw : ∀ X, ¬ Conn (Tch L) X → w X = 0)
    (hmid : ∀ k, (yv L Om x₀ i).pos k = L * (up (L := L) (yv L Om x₀ i)).pos k) (Z : Finset Blk) (φ : 𝔽) :
    B.Brest Om V0 x₀ Fr i w Z φ =
      ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z), B.tX Om V0 i w X Z φ +
        ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
          B.GX6 Om Fr i w (up (L := L) (yv L Om x₀ i)) X φ := by
  rw [Brest, LL0_split hw]
  have h1 : ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z), B.tX Om V0 i w X Z φ =
      B.relP Om x₀ Fr i w Z φ + ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
          B.GX6 Om Fr i w (up (L := L) (yv L Om x₀ i)) X φ := by
    rw [relP]
    split_ifs with hZ
    · subst hZ
      rw [filter_true_of_mem fun X hX => Sg_up h hmid hX, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun X hX => ?_
      exact tX_good6 h (mem_filter.1 hX).2.2.1 (Sg_up h hmid hX) φ
    · rw [filter_eq_empty_iff.2 fun X hX h2 => hZ (h2.symm.trans (Sg_up h hmid hX)), sum_empty, sum_empty,
        add_zero]
  rw [h1]; ring

/-- **引理 9.7(b)，`h` 范数。** 设 `y = y_i` 是锚块，`l = up y`，`y` 是 `l` 的中心子块，插入 `w` 是偶的，
`n` 是它的范数。则主项 `𝓛⁰w` 等于支在单个块 `l` 上的相关部分 `relP`（多项式 `∑ p_X` 乘新块的权）加 `𝓑w`，
`𝓑w` 的范数 `≤ (θ_w + C₉₇ K₆ λ²δ²) n`；每个 `p_X` 的系数以常数乘 `ω(X)` 为界。 -/
theorem lemma_9_7_b (h : Levels L Om) (hE : B.Est κ₀ cP R) (hT : B.EstT lam K₀) (h6 : B.Est6 K₆)
    (hcP : 0 ≤ cP) (hM : (Real.exp 4 * 2 ^ Dg L) ^ 217 ≤ M₁)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hlδ : lam ^ 2 ≤ δ) (hw : InsF F Om x₀ M₁ i w ω n)
    (hev : ∀ X φ, w X (-φ) = w X φ) (hy : yv L Om x₀ i ∈ mg L Om i)
    (hmid : ∀ k, (yv L Om x₀ i).pos k = L * (up (L := L) (yv L Om x₀ i)).pos k)
    (hS : ∀ x ∈ kids L {up (L := L) (yv L Om x₀ i)}, (∀ k, |x.pos k - (yv L Om x₀ i).pos k| ≤ 14) →
      Fr.Sc {x} (up (L := L) (yv L Om x₀ i)) lam δ) :
    (∀ Z φ, B.LL0 Om V0 x₀ i w Z φ = B.relP Om x₀ Fr i w Z φ + B.Brest Om V0 x₀ Fr i w Z φ) ∧
    (∀ Z, F.Bd Z (B.Brest Om V0 x₀ Fr i w Z) (ωB L Om x₀ K₆ lam δ i ω Z)) ∧
    (∑ Z ∈ (tl L Om (i + 1)).powerset.filter (fun Z => yv L Om x₀ (i + 1) ∈ Z),
      gw (γl Om M₁ (i + 1)) Z * ωB L Om x₀ K₆ lam δ i ω Z ≤
        (θw (2 ^ Dg L) M₁ + C97 * K₆ * (lam ^ 2 * δ ^ 2)) * n) ∧
    ∀ X ∈ Sg L Om x₀ i,
      |Frame.c₀ (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X)| ≤ 2 ^ 16 * ω X ∧
      |Fr.c₂ (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X)| ≤ 2 ^ 33 * ω X ∧
      (∀ ν, |Fr.cx (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X) ν| ≤ 2 ^ 41 * ω X) ∧
      |Fr.c₄ (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X)| ≤ 2 ^ 50 * ω X := by
  have hω := hw.num
  have hN := normSys F
  have hC : (1 : ℝ) ≤ 2 ^ Dg L := one_le_pow₀ one_le_two
  have hSX : ∀ X ∈ Sg L Om x₀ i, Fr.Sc X (up (L := L) (yv L Om x₀ i)) lam δ := fun X hX => by
    obtain ⟨_, h4, h5, h8, h7⟩ := mem_filter.1 hX
    have hs : ∀ x ∈ X, Fr.Sc {x} (up (L := L) (yv L Om x₀ i)) lam δ := fun x hx => by
      refine hS x ?_ fun k => small_near h.odd.pos h7 h8 (fun x hx => (mem_mg.1 (h5 hx)).1) h4 hx k
      refine (mem_kids h.odd (i := i) fun l hl => ?_).2 (mem_singleton.2
        (up_mid h.odd h.large (fun x hx => (mem_mg.1 (h5 hx)).1) h7 h8 h4 hmid hx))
      rw [mem_singleton.1 hl]; simp [up, (mem_mg.1 hy).1]
    exact ⟨fun x hx => (hs x hx).one_le x (mem_singleton_self x),
      fun x hx => (hs x hx).ξ_le x (mem_singleton_self x), (hs _ h4).e_sc,
      fun x hx => (hs x hx).d_sc x (mem_singleton_self x),
      fun x hx => (hs x hx).r_sc x (mem_singleton_self x)⟩
  refine ⟨fun Z φ => by rw [Brest]; ring, fun Z => ?_, ?_, fun X hX => ?_⟩
  · have h1 : B.Brest Om V0 x₀ Fr i w Z = _ := funext fun φ => Brest_eq h hw.conn hmid Z φ
    rw [h1, ωB]
    refine hN.add (hN.sum _ fun X hX => ?_) (hN.sum _ fun X hX => ?_)
    · obtain ⟨h1, h2⟩ := mem_filter.1 hX
      obtain ⟨h3, h4, _⟩ := mem_filter.1 h1
      have h5 := tX_bad (V0 := V0) h hE hcP h3 (hw.bd X h3 h4) (hω.nonneg X)
      rwa [h2] at h5
    · obtain ⟨h1, h2⟩ := mem_filter.1 hX
      obtain ⟨h3, h4, h5, h8, h7⟩ := mem_filter.1 h1
      have h9 := GX6_bd h hE hT h6 hδ hδ1 hlδ h4 h5 (Sg_up h hmid h1) h8 (hSX X h1) (hw.bd X h3 h4)
        (hev X) (hω.nonneg X)
      rwa [← Sg_up h hmid h1, h2] at h9
  · set y := yv L Om x₀ i with hydef
    set P := (tl L Om (i + 1)).powerset.filter fun Z => yv L Om x₀ (i + 1) ∈ Z with hP
    have hM1 : 1 ≤ M₁ := by
      have key : ∀ C : ℝ, 1 ≤ C → (Real.exp 4 * C) ^ 217 ≤ M₁ → 1 ≤ M₁ := fun C h2 h3 =>
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) h2)).trans h3
      exact key _ hC hM
    have hg1 := one_le_γl (Om := Om) hM1
    have hC0 : (0 : ℝ) ≤ 2 ^ Dg L := zero_le_one.trans hC
    set e₁ := C97 * K₆ * (lam ^ 2 * δ ^ 2) with he₁
    have he₁0 : 0 ≤ e₁ := mul_nonneg (mul_nonneg C97_nonneg h6.K₆_nonneg)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hnn : ∀ X, 0 ≤ gw (γl Om M₁ i) X * ω X := fun X =>
      mul_nonneg (gw_nonneg (hg1 i) X) (hω.nonneg X)
    have hSg : ∀ X ∈ Sg L Om x₀ i, X ∈ (tl L Om i).powerset.filter (fun X => y ∈ X) ∧
        X ⊆ mg L Om i ∧ X.card ≤ 8 := fun X hX => by
      obtain ⟨h3, h4, h5, h6, _⟩ := mem_filter.1 hX
      exact ⟨mem_filter.2 ⟨mem_powerset.2 (mem_polys.1 h3).1, h4⟩, h5, h6⟩
    have hSgn : ∑ X ∈ Sg L Om x₀ i, gw (γl Om M₁ i) X * ω X ≤ n :=
      (sum_le_sum_of_subset_of_nonneg (fun X hX => (hSg X hX).1) fun X _ _ => hnn X).trans hω.sum
    have hup : ∀ X ∈ Sg L Om x₀ i, gw (γl Om M₁ (i + 1)) (X.image (up (L := L))) ≤ gw (γl Om M₁ i) X := by
      intro X hX
      have h5 := (hSg X hX).2.1
      rw [gw_const (c := M₁ ^ 2) fun x hx => by rw [γl, if_pos (up_act h i h5 hx)],
        gw_const (c := M₁ ^ 2) fun x hx => by rw [γl, if_pos (mg_act (h5 hx))]]
      exact pow_le_pow_right₀ (one_le_pow₀ hM1) card_image_le
    have s2 : ∑ Z ∈ P, gw (γl Om M₁ (i + 1)) Z *
        ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z),
          2 ^ (Z ∩ act Om (i + 1)).card * ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X) ≤
        θw (2 ^ Dg L) M₁ * n := by
      have h1 : ∑ Z ∈ P, gw (γl Om M₁ (i + 1)) Z *
          ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z),
            2 ^ (Z ∩ act Om (i + 1)).card * ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X) ≤
          ∑ Z ∈ P, ∑ X ∈ (Sb L Om x₀ i).filter (fun X => X.image (cls L Om i) = Z),
            θw (2 ^ Dg L) M₁ * (gw (γl Om M₁ i) X * ω X) := by
        refine sum_le_sum fun Z _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun X hX => ?_
        obtain ⟨h2, h3⟩ := mem_filter.1 hX
        obtain ⟨h4, h5, h6, h7⟩ := mem_filter.1 h2
        have h8 := mass_one h hC hM i (mem_polys.1 h4).1 h6
          ⟨y, Finset.mem_sdiff.2 ⟨h5, fun h9 => fz_act h9 (mg_act hy)⟩⟩
        rw [if_neg h7, h3] at h8
        have h9 := two_absorb (L := L) (Om := Om) (i := i) hM1 Z
        calc _ = gw (γl Om M₁ (i + 1)) Z * 2 ^ (Z ∩ act Om (i + 1)).card *
              ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X) := by ring
          _ ≤ gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) Z *
              ((2 ^ Dg L) ^ (X \ fz L Om i).card * ω X) :=
              mul_le_mul_of_nonneg_right h9 (mul_nonneg (pow_nonneg hC0 _) (hω.nonneg X))
          _ = gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) Z *
              (2 ^ Dg L) ^ (X \ fz L Om i).card * ω X := by ring
          _ ≤ θw (2 ^ Dg L) M₁ * gw (γl Om M₁ i) X * ω X :=
              mul_le_mul_of_nonneg_right h8 (hω.nonneg X)
          _ = _ := by ring
      have hθ0 := θw_nonneg hC hM1
      refine h1.trans ((sum_fib_le P _ _ _ fun X _ => mul_nonneg hθ0 (hnn X)).trans ?_)
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum_of_subset_of_nonneg (fun X hX => ?_)
        fun X _ _ => hnn X) hω.sum) hθ0
      obtain ⟨h4, h5, _⟩ := mem_filter.1 hX
      exact mem_filter.2 ⟨mem_powerset.2 (mem_polys.1 h4).1, h5⟩
    have s3 : ∑ Z ∈ P, gw (γl Om M₁ (i + 1)) Z *
        ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z), e₁ * ω X ≤ e₁ * n := by
      have h1 : ∑ Z ∈ P, gw (γl Om M₁ (i + 1)) Z *
          ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z), e₁ * ω X ≤
          ∑ Z ∈ P, ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
            e₁ * (gw (γl Om M₁ i) X * ω X) := by
        refine sum_le_sum fun Z _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun X hX => ?_
        obtain ⟨h2, h3⟩ := mem_filter.1 hX
        have h4 := hup X h2
        rw [h3] at h4
        calc _ = e₁ * (gw (γl Om M₁ (i + 1)) Z * ω X) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (hω.nonneg X)) he₁0
      refine h1.trans ((sum_fib_le P _ _ _ fun X _ => mul_nonneg he₁0 (hnn X)).trans ?_)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hSgn he₁0
    simp only [ωB, mul_add, sum_add_distrib]
    rw [add_mul]
    exact add_le_add s2 s3
  · obtain ⟨h3, h4, h5, h8, h7⟩ := mem_filter.1 hX
    exact pX_coef hE hT h5 (Sg_up h hmid hX) h8 (hSX X hX) (hw.bd X h3 h4) (hω.nonneg X)

end Bulk

end

end Flow

end ConformalPhi4
