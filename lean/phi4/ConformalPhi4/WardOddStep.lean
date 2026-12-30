import ConformalPhi4.WardOddBound

/-! 引理 9.7(c)(d)。粗像为单块时的奇插入一步。 -/

open Finset
namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace Bulk

variable (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ) (x₀ : Blk)

/-- 从 `w(X)` 提出的多项式 `p_X`。 -/
noncomputable def oddX {y : Blk} (Fr : Frame F y) (S : Finset (Fin 3)) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (X : Finset Blk) : 𝔽 → ℝ :=
  Fr.oddPoly S (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X)

/-- 主项的收缩部分。 -/
noncomputable def oddGX {y : Blk} (Fr : Frame F y) (S : Finset (Fin 3)) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (l : Blk) (X : Finset Blk)
    (φ : 𝔽) : ℝ :=
  (Real.exp (B.E0 l))⁻¹ * (Fr.oddRest S (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X) φ *
    Real.exp (-∑ x ∈ kids L {l} \ X, B.Vt x φ))

/-- 主项的相关部分：`(∑_X p_X) e^{-Ṽ(l) - E₀(l)}`，支在一个新块 `l` 上。 -/
noncomputable def oddPart {y : Blk} (Fr : Frame F y) (S : Finset (Fin 3)) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  if Z = {up (L := L) y} then (∑ X ∈ Sg L Om x₀ i, B.oddX Om Fr S i w X φ) *
    ((Real.exp (B.E0 (up (L := L) y)))⁻¹ * Real.exp (-∑ x ∈ kids L {up (L := L) y}, B.Vt x φ)) else 0

variable {B Om V0 x₀} {κ₀ cP R lam K₀ K₆ δ A M₁ n : ℝ} {i : ℕ} {w : Finset Blk → 𝔽 → ℝ}
  {X : Finset Blk} {y : Blk} {Fr : Frame F y} {S : Finset (Fin 3)} {σ : ℝ}

omit [MeasurableAdd₂ 𝔽] [MeasurableNeg 𝔽] in
lemma tX_good_odd (h : Levels L Om) {l : Blk} (hX : X ⊆ mg L Om i) (hXl : X.image (up (L := L)) = {l}) (φ : 𝔽) :
    B.tX Om V0 i w X {l} φ = B.oddX Om Fr S i w X φ *
      ((Real.exp (B.E0 l))⁻¹ * Real.exp (-∑ x ∈ kids L {l}, B.Vt x φ)) + B.oddGX Om Fr S i w l X φ := by
  have hZa : ({l} : Finset Blk) ⊆ act Om (i + 1) := hXl ▸ up_act h i hX
  have hZl : ∀ l' ∈ ({l} : Finset Blk), l'.lev = i + 1 := fun l' hl => (mem_act.1 (hZa hl)).1
  obtain ⟨hu, hkm⟩ := units_eq h i hZa
  have hXk : X ⊆ kids L {l} := fun x hx => (mem_kids h.odd hZl).2 (hXl ▸ mem_image_of_mem _ hx)
  have h1 : ∏ l' ∈ ({l} : Finset Blk), B.cst ((mg L Om i).image (cls L Om i)) l' = Real.exp (B.E0 l) := by
    rw [prod_singleton, cst, if_pos (by rw [image_mg h i]; exact hZa (mem_singleton_self l))]
  have h2 : Extraction.wt (vS (mg L Om i) B.Vt (B.Vv V0) φ) (kids L {l} \ X) =
      Real.exp (-∑ x ∈ kids L {l} \ X, B.Vt x φ) := by
    rw [Extraction.wt, ← sum_neg_distrib, Real.exp_sum]
    exact prod_congr rfl fun x hx => by rw [vS, if_pos (hkm (Finset.mem_sdiff.1 hx).1)]
  have h3 : Real.exp (-∑ x ∈ kids L {l}, B.Vt x φ) = B.eVt X φ *
      Real.exp (-∑ x ∈ kids L {l} \ X, B.Vt x φ) := by
    rw [eVt, ← Real.exp_sum, ← Real.exp_add, ← sum_sdiff hXk, sum_neg_distrib]
    congr 1; ring
  have h4 : 𝔼 (B.N i) (KS (B.N i) (B.cells Om i) w φ X) = kS (B.N i) (B.cells Om i) (w X) φ := rfl
  rw [tX, hu, h1, h2, h4, h3, oddGX, Frame.oddRest, oddX]; ring

theorem oddGX_bd (h : Levels L Om) (hE : B.Est κ₀ cP R) (hT : B.EstT lam K₀) (h6 : B.Est6 K₆)
    (hδ : 0 < δ) (hξ : S = univ ∨ lam*δ ≤ σ) (hr : lam*δ^2 ≤ σ)
    (hs : lam^3 ≤ σ) (hyX : y ∈ X) (hX : X ⊆ mg L Om i)
    (hXl : X.image (up (L := L)) = {up (L := L) y}) (h8 : X.card ≤ 8)
    (hS : Fr.Sc X (up (L := L) y) lam δ) (hw : F.Bd X (w X) A) (ho : ∀ φ, w X (-φ) = -w X φ) (hA : 0 ≤ A) :
    F.Bd {up (L := L) y} (B.oddGX Om Fr S i w (up (L := L) y) X) (C97 * K₆ * σ * A) := by
  set l := up (L := L) y with hl
  have hZa : ({l} : Finset Blk) ⊆ act Om (i + 1) := hXl ▸ up_act h i hX
  have hZl : ∀ l' ∈ ({l} : Finset Blk), l'.lev = i + 1 := fun l' hl => (mem_act.1 (hZa hl)).1
  have hXk : X ⊆ kids L {l} := fun x hx => (mem_kids h.odd hZl).2 (hXl ▸ mem_image_of_mem _ hx)
  have hb := (kS_half hT hX hw hA).1
  have hW := eVt_nice (B := B) X
  have nJ := Frame.oddRest_nice (Fr := Fr) (S := S) hyX hb hW
  have hup : ∀ {a : 𝔽 → ℝ} {Y : Finset Blk}, Y ⊆ kids L {l} → F.Nice Y a → F.Nice {l} a := by
    intro a Y hY ha
    refine ⟨fun φ ψ hφ => ha.loc φ ψ fun x hx => ?_, ha.meas, ha.sm⟩
    exact le_antisymm ((F.p_up x _).trans (hφ _ ((mem_kids h.odd hZl).1 (hY hx))).le)
      (apply_nonneg _ _)
  have n2 : F.Nice {l} fun φ => Real.exp (-∑ x ∈ kids L {l} \ X, B.Vt x φ) :=
    hup sdiff_subset (Nice.sum _ fun x hx => (B.nice_Vt x).mono (singleton_subset_iff.2 hx)).neg.exp
  refine ⟨(nice_const _ _).mul ((hup hXk nJ).mul n2), fun φ f hf => ?_⟩
  have hf1 : F.p l f ≤ 1 := hf l (mem_singleton_self l)
  obtain ⟨z0, z1⟩ := eVt_zero hT h8
  have hq1 : ∀ φ, 1 ≤ Real.exp (F.Q l φ / 2) := fun φ =>
    Real.one_le_exp (by have := F.Q_nonneg l φ; positivity)
  have hJ₃ : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → JetK.J (fun s : ℝ =>
      ((Fr.oddRest S (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X) (φ + s • f) : ℝ) : ℂ)) 0 ≤
        2 ^ 68 * A * ((1 + F.p y φ) ^ 4 * Real.exp (F.Q l φ / 2)) := fun φ f hf => by
    refine (Frame.oddRest_bound (Fr := Fr) (S := S) hyX hb hW (B := 2 ^ 8 * A) (by positivity)
      (q := fun φ => Real.exp (F.Q l φ / 2)) hq1 (by simp only [hT.Q0, zero_div, Real.exp_zero])
      (fun φ f hf => kS_half1 hT hX hXl h8 hw hA hf) (fun φ f hf => eVt_bd hE h8 hf) z0 z1
      hS.one_le hS.ξ_le hf).trans (le_of_eq (by ring))
  have hP : 0 ≤ F.p l φ := apply_nonneg _ _
  have hlam := hT.lam_pos
  have hs0 := (pow_pos hlam 3).le.trans hs
  have hn := Frame.oddRest_normalized (Fr := Fr) (S := S) hyX hb hW z0.ne'
  have hx' (x) (hx : x ∈ X) : up (L := L) x = l :=
    mem_singleton.mp (hXl ▸ mem_image_of_mem _ hx)
  have hT₃ := taylor_odd nJ (Frame.oddRest_neg (Fr := Fr) (S := S) ((B.N i).kS_odd hw.1.meas ho) (eVt_even h6 X)) (A := 2 ^ 68 * A)
    (g := fun φ => (1 + F.p y φ) ^ 4 * Real.exp (F.Q l φ / 2)) (by positivity)
    (fun φ => by have : 0 ≤ F.p y φ := apply_nonneg _ _; positivity)
    (fun t ht0 ht1 φ => by
      have h0 : 0 ≤ F.p y φ := apply_nonneg _ _
      have h1 := (F.Q_cvx l).2 (Set.mem_univ φ) (Set.mem_univ (0 : 𝔽)) ht0 (by linarith : 0 ≤ 1 - t)
        (by ring)
      rw [smul_zero, add_zero, hT.Q0, smul_zero, add_zero, smul_eq_mul] at h1
      have h3 : t * F.Q l φ ≤ F.Q l φ := mul_le_of_le_one_left (F.Q_nonneg l φ) ht1
      have h4 : F.p y (t • φ) ≤ F.p y φ := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg ht0]; exact mul_le_of_le_one_left h0 ht1
      have h5 : 0 ≤ F.p y (t • φ) := apply_nonneg _ _
      refine mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 4)
        (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)) hJ₃
    hlam hT.lam_le hP hn.1 (hξ.imp (fun (hfull : S = univ) ν => hn.2 ν (by rw [hfull]; exact mem_univ ν)) id) hr hs
    (φ := φ) (f := f)
    (fun x hx => by have hu := hT.scale x φ; rwa [hx' x hx] at hu)
    (fun x hx => by
      have hu := hT.scale x f
      rw [hx' x hx] at hu
      exact hu.trans (mul_le_of_le_one_right hlam.le hf1))
    (hS.dec hlam.le hδ.le le_rfl) (hS.dec hlam.le hδ.le hf1)
  have hT2 := h6.B23 l (by rw [hZl l (mem_singleton_self l)]; omega) X hXk h8 φ f hf1
  set e := Real.exp (F.Q l φ / 2) with he
  have he2 : e * e = ∏ l' ∈ ({l} : Finset Blk), F.G l' φ := by
    rw [prod_singleton, he, ← Real.exp_add, G]; congr 1; ring
  have he0 : 0 < e := Real.exp_pos _
  set J₂ := JetK.J (fun s : ℝ => ((Real.exp (-∑ x ∈ kids L {l} \ X, B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 with hJ₂
  have hJ20 : 0 ≤ J₂ := J_nonneg _ _
  have c0 : 0 < (Real.exp (B.E0 l))⁻¹ := inv_pos.2 (Real.exp_pos _)
  have c1 : (Real.exp (B.E0 l))⁻¹ ≤ 2 ^ 8 := by
    have := (prod_E0_inv hE (Z := {l}) (by simp)).2
    rwa [prod_singleton] at this
  have h1 := J_mul_le (nJ.d2 φ f 0) (n2.d2 φ f 0)
  have h2 := J_smul_le (((Real.exp (B.E0 l))⁻¹ : ℝ) : ℂ) ((nJ.d2 φ f 0).mul (n2.d2 φ f 0))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0] at h2
  have hpy : F.p y φ ≤ F.p l φ := F.p_up y φ
  have hpy0 : 0 ≤ F.p y φ := apply_nonneg _ _
  have hC6 : 0 ≤ C6 := by unfold C6; positivity
  have hT3 : JetK.J (fun s : ℝ => ((Fr.oddRest S (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X) (φ + s • f) : ℝ) : ℂ)) 0 ≤
      C6 * σ * (2 ^ 68 * A * e) * (1 + F.p l φ) ^ 10 := by
    refine hT₃.trans ?_
    have h4 : (1 + F.p y φ) ^ 4 ≤ (1 + F.p l φ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    calc _ ≤ C6 * σ * (1 + F.p l φ) ^ 6 * (2 ^ 68 * A * ((1 + F.p l φ) ^ 4 * e)) := by
          gcongr
      _ = _ := by ring
  simp only [oddGX, Complex.ofReal_mul]
  calc _ ≤ _ := h2
    _ ≤ 2 ^ 8 * ((C6 * σ * (2 ^ 68 * A * e) * (1 + F.p l φ) ^ 10) * J₂) :=
        mul_le_mul c1 (h1.trans (mul_le_mul_of_nonneg_right hT3 hJ20)) (J_nonneg _ _) (by norm_num)
    _ = 2 ^ 76 * C6 * σ * A * e * (J₂ * (1 + F.p l φ) ^ 10) := by ring
    _ ≤ 2 ^ 76 * C6 * σ * A * e * (K₆ * e) := mul_le_mul_of_nonneg_left hT2 (by positivity)
    _ = _ := by rw [← he2, C97]; ring

end Bulk

end

end Flow

end ConformalPhi4

