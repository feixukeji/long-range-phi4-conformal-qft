/-
主项 `𝓛⁰ w` 的分解：`𝓛⁰ w = ∑_X t_X`。对小的 `X ⊂ Ω_{i+1}`，

  `t_X = a_X e^{-V'(Z)} + a_X · err_Z + G_X`，`Z = L⁻¹ X̄`，

`G_X` 由一阶 Taylor 展开得因子 `λ`（常数与 `L` 无关），`err_Z` 是 `V' - Ṽ_L = -V_{F₁}` 与真空能的贡献。
-/
import ConformalPhi4.InsTaylor

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace Bulk

variable (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ) (x₀ : Blk)

/-- 主项中 `X` 的一项。 -/
noncomputable def tX (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (X Z : Finset Blk) (φ : 𝔽) : ℝ :=
  (∏ l ∈ Z, B.cst ((mg L Om i).image (cls L Om i)) l)⁻¹ *
    (𝔼 (B.N i) (KS (B.N i) (B.cells Om i) w φ X) *
      wt (vS (mg L Om i) B.Vt (B.Vv V0) φ) (units (cls L Om i) (tl L Om i) Z \ X))

lemma LL0_eq (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) :
    B.LL0 Om V0 x₀ i w Z φ =
      ∑ X ∈ (polys (tl L Om i)).filter (fun X => yv L Om x₀ i ∈ X ∧ X.image (cls L Om i) = Z),
        B.tX Om V0 i w X Z φ := by
  rw [LL0, mul_sum]; rfl

/-- 提出的常数。 -/
noncomputable def aX (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (X : Finset Blk) : ℝ :=
  kS (B.N i) (B.cells Om i) (w X) 0 * ∏ x ∈ X, Real.exp (B.Vt x 0)

/-- 减去常数项之后的活动度。 -/
noncomputable def J1 (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (X : Finset Blk) (φ : 𝔽) : ℝ :=
  kS (B.N i) (B.cells Om i) (w X) φ - B.aX Om i w X * ∏ x ∈ X, Real.exp (-B.Vt x φ)

/-- 主项的收缩部分。 -/
noncomputable def GX (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (X : Finset Blk) (φ : 𝔽) : ℝ :=
  (∏ l ∈ X.image (up (L := L)), Real.exp (B.E0 l))⁻¹ * (B.J1 Om i w X φ *
    Real.exp (-∑ x ∈ kids L (X.image (up (L := L))) \ X, B.Vt x φ))

/-- `e^{-Ṽ_L}` 与新的权之差。 -/
noncomputable def errZ (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  (∏ l ∈ Z, Real.exp (B.E0 l))⁻¹ * Real.exp (-∑ x ∈ kids L Z, B.Vt x φ) -
    ∏ l ∈ Z, Real.exp (-B.V l φ)

variable {B Om V0 x₀} {κ₀ cP R lam K₀ A : ℝ} {i : ℕ}

/-- `Z ⊂ Ω_{i+1}` 中的旧块。 -/
lemma units_eq (h : Levels L Om) (i : ℕ) {Z : Finset Blk} (hZ : Z ⊆ act Om (i + 1)) :
    units (cls L Om i) (tl L Om i) Z = kids L Z ∧ kids L Z ⊆ mg L Om i := by
  have hZl : ∀ l ∈ Z, l.lev = i + 1 := fun l hl => (mem_act.1 (hZ hl)).1
  have h1 : kids L Z ⊆ mg L Om i := by
    intro x hx
    have h2 := (mem_kids h.odd hZl).1 hx
    obtain ⟨h3, h4⟩ := mem_act.1 (hZ h2)
    exact mem_mg.2 ⟨by simpa [up] using h3, h.child h4, h4⟩
  refine ⟨?_, h1⟩
  ext x
  rw [units, mem_filter]
  constructor
  · rintro ⟨h2, h3⟩
    have h4 : x ∈ mg L Om i := by
      by_contra h5
      rw [cls_not_mg h2 h5] at h3
      rcases mem_tl.1 h2 with h6 | h6
      · exact fz_act_succ h6 (hZ h3)
      · exact act_succ h6 (hZ h3)
    rw [cls_mg h4] at h3
    exact (mem_kids h.odd hZl).2 h3
  · intro hx
    have h4 := h1 hx
    exact ⟨mem_tl.2 (Or.inr (mg_act h4)), by rw [cls_mg h4]; exact (mem_kids h.odd hZl).1 hx⟩

lemma up_image (i : ℕ) {X : Finset Blk} (hX : X ⊆ mg L Om i) :
    X.image (cls L Om i) = X.image (up (L := L)) := image_congr fun x hx => cls_mg (hX hx)

lemma up_act (h : Levels L Om) (i : ℕ) {X : Finset Blk} (hX : X ⊆ mg L Om i) :
    X.image (up (L := L)) ⊆ act Om (i + 1) := by
  rw [← up_image i hX, ← image_mg h i]; exact image_subset_image hX

/-- 小集的主项的分解。 -/
lemma tX_good (h : Levels L Om) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) {X : Finset Blk}
    (hX : X ⊆ mg L Om i) (φ : 𝔽) :
    B.tX Om V0 i w X (X.image (up (L := L))) φ =
      B.aX Om i w X * ∏ l ∈ X.image (up (L := L)), Real.exp (-B.V l φ) +
        B.aX Om i w X * B.errZ (X.image (up (L := L))) φ + B.GX Om i w X φ := by
  set Z := X.image (up (L := L)) with hZ
  have hZa := up_act h i hX
  have hZl : ∀ l ∈ Z, l.lev = i + 1 := fun l hl => (mem_act.1 (hZa hl)).1
  obtain ⟨hu, hkm⟩ := units_eq h i hZa
  have hXk : X ⊆ kids L Z := fun x hx => (mem_kids h.odd hZl).2 (mem_image_of_mem _ hx)
  have h1 : ∏ l ∈ Z, B.cst ((mg L Om i).image (cls L Om i)) l = ∏ l ∈ Z, Real.exp (B.E0 l) :=
    prod_congr rfl fun l hl => by rw [cst, if_pos (by rw [image_mg h i]; exact hZa hl)]
  have h2 : wt (vS (mg L Om i) B.Vt (B.Vv V0) φ) (kids L Z \ X) =
      Real.exp (-∑ x ∈ kids L Z \ X, B.Vt x φ) := by
    rw [wt, ← sum_neg_distrib, Real.exp_sum]
    exact prod_congr rfl fun x hx => by rw [vS, if_pos (hkm (Finset.mem_sdiff.1 hx).1)]
  have h3 : Real.exp (-∑ x ∈ kids L Z, B.Vt x φ) = (∏ x ∈ X, Real.exp (-B.Vt x φ)) *
      Real.exp (-∑ x ∈ kids L Z \ X, B.Vt x φ) := by
    rw [← Real.exp_sum, ← Real.exp_add, ← sum_sdiff hXk, sum_neg_distrib]
    congr 1; ring
  rw [tX, hu, h1, h2, GX, errZ, J1, h3]
  have h4 : 𝔼 (B.N i) (KS (B.N i) (B.cells Om i) w φ X) = kS (B.N i) (B.cells Om i) (w X) φ := rfl
  rw [h4]; ring

/-! ### 界 -/

lemma exp_log2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)

lemma prod_E0_inv (hE : B.Est κ₀ cP R) {Z : Finset Blk} (hZ : Z.card ≤ 8) :
    0 < (∏ l ∈ Z, Real.exp (B.E0 l))⁻¹ ∧ (∏ l ∈ Z, Real.exp (B.E0 l))⁻¹ ≤ 2 ^ 8 := by
  refine ⟨inv_pos.2 (prod_pos fun _ _ => Real.exp_pos _), ?_⟩
  rw [← prod_inv_distrib]
  calc _ ≤ ∏ _l ∈ Z, (2 : ℝ) := prod_le_prod (fun _ _ => (inv_pos.2 (Real.exp_pos _)).le) fun l _ => by
        rw [← Real.exp_neg]
        have h1 := (abs_le.1 (hE.B12 l)).1
        calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
          _ = 2 := exp_log2
    _ = 2 ^ Z.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hZ

variable {w : Finset Blk → 𝔽 → ℝ} {X : Finset Blk}

lemma kS_half (hT : B.EstT lam K₀) (hX : X ⊆ mg L Om i) (hw : F.Bd X (w X) A) (hA : 0 ≤ A) :
    F.Nice X (kS (B.N i) (B.cells Om i) (w X)) ∧ ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) →
      J (fun s : ℝ => ((kS (B.N i) (B.cells Om i) (w X) (φ + s • f) : ℝ) : ℂ)) 0 ≤
        A * (2 ^ X.card * Real.exp (∑ l ∈ X.image (up (L := L)), F.Q l φ / 2)) :=
  kS_bd (hT.B1h i) (fun x hx => (mem_mg.1 (hX hx)).1) hw hA

lemma aX_le (hT : B.EstT lam K₀) (hX : X ⊆ mg L Om i) (h8 : X.card ≤ 8) (hw : F.Bd X (w X) A)
    (hA : 0 ≤ A) : |B.aX Om i w X| ≤ 2 ^ 16 * A := by
  have h1 := (kS_half hT hX hw hA).2 0 0 fun x _ => by rw [map_zero]; exact zero_le_one
  have h2 := (norm_le_J _ _).trans h1
  simp only [smul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs, hT.Q0, zero_div, sum_const_zero,
    Real.exp_zero, mul_one] at h2
  have h3 : |∏ x ∈ X, Real.exp (B.Vt x 0)| ≤ 2 ^ X.card := by
    rw [abs_of_pos (prod_pos fun _ _ => Real.exp_pos _), ← prod_const]
    refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun x _ => ?_
    calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 ((abs_le.1 (hT.Vt0 x)).2)
      _ = 2 := exp_log2
  have h4 : (2 : ℝ) ^ X.card ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) h8
  rw [aX, abs_mul]
  calc _ ≤ (A * 2 ^ X.card) * 2 ^ X.card := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    _ ≤ (A * 2 ^ 8) * 2 ^ 8 := by gcongr
    _ = _ := by ring

/-- `J₁` 的界（常数与 `L` 无关），`J₁(0) = 0`。 -/
lemma J1_bd (hE : B.Est κ₀ cP R) (hT : B.EstT lam K₀) (hX : X ⊆ mg L Om i) (h8 : X.card ≤ 8)
    (hw : F.Bd X (w X) A) (hA : 0 ≤ A) :
    F.Nice X (B.J1 Om i w X) ∧ B.J1 Om i w X 0 = 0 ∧ ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) →
      J (fun s : ℝ => ((B.J1 Om i w X (φ + s • f) : ℝ) : ℂ)) 0 ≤
        2 ^ 25 * A * Real.exp (∑ l ∈ X.image (up (L := L)), F.Q l φ / 2) := by
  obtain ⟨h1, h2⟩ := kS_half hT hX hw hA
  have h3 : F.Nice X fun φ => ∏ x ∈ X, Real.exp (-B.Vt x φ) := Nice.prod _ fun x hx =>
    (B.nice_Vt x).neg.exp.mono (singleton_subset_iff.2 hx)
  have ha := aX_le hT hX h8 hw hA
  refine ⟨h1.sub ((nice_const _ _).mul h3), ?_, fun φ f hf => ?_⟩
  · have h4 : (∏ x ∈ X, Real.exp (B.Vt x 0)) * ∏ x ∈ X, Real.exp (-B.Vt x 0) = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun x _ => by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [J1, aX, mul_assoc, h4]; ring
  · have h5 : J (fun s : ℝ => ((∏ x ∈ X, Real.exp (-B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 ≤ 2 ^ 8 := by
      have h6 : ∀ x ∈ X, D2at (fun s : ℝ => ((Real.exp (-B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 :=
        fun x _ => (B.nice_Vt x).neg.exp.d2 φ f 0
      have h7 := J_prod_le X h6
      simp only [Complex.ofReal_prod]
      refine h7.trans ((prod_le_prod (fun _ _ => J_nonneg _ _) fun x hx =>
        hE.B3 x φ f (hf x hx)).trans ?_)
      rw [prod_const]; exact pow_le_pow_right₀ (by norm_num) h8
    have h6 := J_sub_le (h1.d2 φ f 0) (((nice_const X (B.aX Om i w X)).mul h3).d2 φ f 0)
    have h7 := J_smul_le ((B.aX Om i w X : ℝ) : ℂ) (h3.d2 φ f 0)
    rw [Complex.norm_real, Real.norm_eq_abs] at h7
    have h9 : 1 ≤ Real.exp (∑ l ∈ X.image (up (L := L)), F.Q l φ / 2) :=
      Real.one_le_exp (sum_nonneg fun l _ => by have := F.Q_nonneg l φ; positivity)
    set e := Real.exp (∑ l ∈ X.image (up (L := L)), F.Q l φ / 2) with he
    have h10 : (2 : ℝ) ^ X.card ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) h8
    simp only [J1, Complex.ofReal_sub, Complex.ofReal_mul]
    simp only [Complex.ofReal_mul] at h6
    calc _ ≤ _ := h6
      _ ≤ A * (2 ^ 8 * e) + 2 ^ 16 * A * 2 ^ 8 := by
          refine add_le_add ((h2 φ f hf).trans ?_) (h7.trans ?_)
          · gcongr
          · exact mul_le_mul ha h5 (J_nonneg _ _) (by positivity)
      _ ≤ A * (2 ^ 8 * e) + 2 ^ 16 * A * 2 ^ 8 * e :=
          add_le_add le_rfl (le_mul_of_one_le_right (by positivity) h9)
      _ = (2 ^ 8 + 2 ^ 24) * (A * e) := by ring
      _ ≤ 2 ^ 25 * (A * e) := mul_le_mul_of_nonneg_right (by norm_num)
          (mul_nonneg hA (zero_le_one.trans h9))
      _ = _ := by ring

/-- **收缩**：`G_X` 的范数带因子 `λ = L^{-Δ}`，常数与 `L` 无关。 -/
theorem GX_bd (h : Levels L Om) (hE : B.Est κ₀ cP R) (hT : B.EstT lam K₀) (hX : X ⊆ mg L Om i)
    (h8 : X.card ≤ 8) (hc : Conn (Tch L) X) (hw : F.Bd X (w X) A) (hA : 0 ≤ A) :
    F.Bd (X.image (up (L := L))) (B.GX Om i w X) (2 ^ 33 * K₀ * lam * A) := by
  set Z := X.image (up (L := L)) with hZ
  have hZa := up_act h i hX
  have hZl : ∀ l ∈ Z, l.lev = i + 1 := fun l hl => (mem_act.1 (hZa hl)).1
  have hXk : X ⊆ kids L Z := fun x hx => (mem_kids h.odd hZl).2 (mem_image_of_mem _ hx)
  have hZ8 : Z.card ≤ 8 := card_image_le.trans h8
  have hZp : IsPoly L (i + 1) Z :=
    ⟨conn_image (q := up (L := L)) (fun x y hxy => tch_mono (sub_up h.odd x) (sub_up h.odd y) hxy) hc,
      hZl⟩
  obtain ⟨n1, n0, hJ⟩ := J1_bd hE hT hX h8 hw hA
  obtain ⟨c0, c1⟩ := prod_E0_inv hE hZ8
  have hup : ∀ {a : 𝔽 → ℝ} {Y : Finset Blk}, Y ⊆ kids L Z → F.Nice Y a → F.Nice Z a := by
    intro a Y hY ha
    refine ⟨fun φ ψ hφ => ha.loc φ ψ fun x hx => ?_, ha.meas, ha.sm⟩
    exact le_antisymm ((F.p_up x _).trans (hφ _ ((mem_kids h.odd hZl).1 (hY hx))).le)
      (apply_nonneg _ _)
  have n2 : F.Nice Z fun φ => Real.exp (-∑ x ∈ kids L Z \ X, B.Vt x φ) :=
    hup sdiff_subset (Nice.sum _ fun x hx => (B.nice_Vt x).mono (singleton_subset_iff.2 hx)).neg.exp
  refine ⟨(nice_const _ _).mul ((hup hXk n1).mul n2), fun φ f hf => ?_⟩
  obtain ⟨l₀, hl₀, hmax⟩ := exists_max_image Z (fun l => F.p l φ) hZp.1.1
  have hq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ φ, ∑ l ∈ Z, F.Q l (t • φ) / 2 ≤ ∑ l ∈ Z, F.Q l φ / 2 := by
    intro t ht0 ht1 φ
    refine sum_le_sum fun l _ => ?_
    have h1 := (F.Q_cvx l).2 (Set.mem_univ φ) (Set.mem_univ (0 : 𝔽)) ht0 (by linarith : 0 ≤ 1 - t)
      (by ring)
    rw [smul_zero, add_zero, hT.Q0, smul_zero, add_zero, smul_eq_mul] at h1
    have h2 := F.Q_nonneg l φ
    have h3 : t * F.Q l φ ≤ F.Q l φ := mul_le_of_le_one_left h2 ht1
    linarith
  have hT1 := taylor1 n1 hT.lam_pos hT.lam_le (apply_nonneg (F.p l₀) φ) (A := 2 ^ 25 * A)
    (by positivity) (q := fun φ => ∑ l ∈ Z, F.Q l φ / 2) hq hJ n0 (φ := φ) (f := f)
    (fun x hx => (hT.scale x φ).trans (mul_le_mul_of_nonneg_left
      (hmax _ (mem_image_of_mem _ hx)) hT.lam_pos.le))
    (fun x hx => (hT.scale x f).trans (mul_le_of_le_one_right hT.lam_pos.le
      (hf _ (mem_image_of_mem _ hx))))
  have hT2 := hT.B23 i Z hZp hZ8 X hXk h8 l₀ hl₀ φ f hf
  set e := Real.exp (∑ l ∈ Z, F.Q l φ / 2) with he
  have he2 : e * e = ∏ l ∈ Z, F.G l φ := by
    rw [he, ← Real.exp_add, ← sum_add_distrib, Real.exp_sum]
    exact prod_congr rfl fun l _ => by rw [G]; congr 1; ring
  set J₂ := J (fun s : ℝ => ((Real.exp (-∑ x ∈ kids L Z \ X, B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 with hJ₂
  have hJ20 : 0 ≤ J₂ := J_nonneg _ _
  have h1 := J_mul_le (n1.d2 φ f 0) (n2.d2 φ f 0)
  have h2 := J_smul_le (((∏ l ∈ Z, Real.exp (B.E0 l))⁻¹ : ℝ) : ℂ) ((n1.d2 φ f 0).mul (n2.d2 φ f 0))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0] at h2
  simp only [GX, Complex.ofReal_mul]
  have hK0 : 0 ≤ K₀ := zero_le_one.trans hT.K₀_ge
  have hl0 := hT.lam_pos.le
  calc _ ≤ _ := h2
    _ ≤ 2 ^ 8 * ((lam * (1 + F.p l₀ φ) * (2 ^ 25 * A) * e) * J₂) :=
        mul_le_mul c1 (h1.trans (mul_le_mul_of_nonneg_right hT1 hJ20)) (J_nonneg _ _) (by norm_num)
    _ = 2 ^ 33 * lam * A * e * (J₂ * (1 + F.p l₀ φ)) := by ring
    _ ≤ 2 ^ 33 * lam * A * e * (K₀ * e) := mul_le_mul_of_nonneg_left hT2 (by positivity)
    _ = _ := by rw [← he2]; ring

/-- `kids` 按所在的新块分组。 -/
lemma sum_kids (hodd : Odd L) {Z : Finset Blk} (hZ : ∀ l ∈ Z, l.lev = i + 1) (g : Blk → ℝ) :
    ∑ x ∈ kids L Z, g x = ∑ l ∈ Z, ∑ x ∈ kids L {l}, g x := by
  rw [← sum_fiberwise_of_maps_to (s := kids L Z) (t := Z) (g := up (L := L))
    fun x hx => (mem_kids hodd hZ).1 hx]
  refine sum_congr rfl fun l hl => sum_congr ?_ fun _ _ => rfl
  ext x
  rw [mem_filter, mem_kids hodd hZ, mem_kids hodd (i := i) (A := {l}) fun l' hl' => by
    rw [mem_singleton.1 hl']; exact hZ l hl, mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hl, h⟩⟩

/-- `err_Z` 的界。 -/
theorem errZ_bd (hodd : Odd L) (hE : B.Est κ₀ cP R) (hR : 2 < R) {Z : Finset Blk}
    (hZ : ∀ l ∈ Z, l.lev = i + 1) (h8 : Z.card ≤ 8) :
    F.Bd Z (B.errZ Z) (2 ^ 8 * (7 * 4 ^ 8 * (2 / R))) := by
  obtain ⟨c0, c1⟩ := prod_E0_inv hE h8
  have hlev : ∀ l ∈ Z, 1 ≤ l.lev := fun l hl => by rw [hZ l hl]; omega
  have hform : ∀ φ, ((B.errZ Z φ : ℝ) : ℂ) = -((((∏ l ∈ Z, Real.exp (B.E0 l))⁻¹ : ℝ) : ℂ) *
      (Complex.exp (∑ l ∈ Z, (((-∑ x ∈ kids L {l}, B.Vt x φ : ℝ) : ℂ) +
        ∑ W ∈ sm L l, (0 : ℂ) * ((B.Fn W l φ : ℝ) : ℂ))) *
        ∏ _a ∈ ({()} : Finset Unit), (Complex.exp (∑ l ∈ Z, ∑ W ∈ sm L l,
          (1 : ℂ) * ((B.Fn W l φ : ℝ) : ℂ)) - 1))) := by
    intro φ
    have h1 : ∏ l ∈ Z, Real.exp (-B.V l φ) = (∏ l ∈ Z, Real.exp (B.E0 l))⁻¹ *
        (Real.exp (-∑ x ∈ kids L Z, B.Vt x φ) *
          Real.exp (∑ l ∈ Z, ∑ W ∈ sm L l, B.Fn W l φ)) := by
      have h0 : (∏ l ∈ Z, Real.exp (B.E0 l))⁻¹ = Real.exp (-∑ l ∈ Z, B.E0 l) := by
        rw [← Real.exp_sum, ← Real.exp_neg]
      rw [h0, ← Real.exp_add, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      rw [sum_kids hodd hZ, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun l hl => ?_
      rw [B.flow l (hlev l hl), E0]
      simp only [Fn, sum_add_distrib]; ring
    rw [errZ, h1, sum_kids hodd hZ]
    simp only [zero_mul, sum_const_zero, add_zero, one_mul, prod_singleton]
    push_cast
    rw [sum_neg_distrib]; ring
  have hnice : F.Nice Z (B.errZ Z) := by
    have h1 : F.Nice Z fun φ => Real.exp (-∑ x ∈ kids L Z, B.Vt x φ) := by
      refine (Nice.sum _ fun x hx => ?_).neg.exp
      exact (nice_up (B.nice_Vt x)).mono (singleton_subset_iff.2 ((mem_kids hodd hZ).1 hx))
    exact ((nice_const _ _).mul h1).sub (Nice.prod _ fun l hl =>
      (B.nice_V l).neg.exp.mono (singleton_subset_iff.2 hl))
  refine ⟨hnice, fun φ f hf => ?_⟩
  have h1 := alt_bound hE (R' := R) (by linarith) (A := Z) hlev ({()} : Finset Unit)
    (fun _ => 0) (fun _ _ => 1) (fun z hz k _ => by
      simp only [Jet.par, prod_singleton, sum_singleton, zero_add, mul_one]
      exact hz ()) φ f hf
  have hd : D2at (fun s : ℝ => Complex.exp (∑ l ∈ Z, (((-∑ x ∈ kids L {l},
      B.Vt x (φ + s • f) : ℝ) : ℂ) + ∑ W ∈ sm L l, (0 : ℂ) * ((B.Fn W l (φ + s • f) : ℝ) : ℂ))) *
        ∏ _a ∈ ({()} : Finset Unit), (Complex.exp (∑ l ∈ Z, ∑ W ∈ sm L l,
          (1 : ℂ) * ((B.Fn W l (φ + s • f) : ℝ) : ℂ)) - 1)) 0 := by
    refine D2at.mul (D2at.cexp (D2at.sum _ fun l hl => D2at.add ?_ (D2at.sum _ fun W _ =>
      (d2at_const _ _).mul ((nice_Fn W l).d2 φ f 0)))) (D2at.prod _ fun _ _ => D2at.sub (D2at.cexp
        (D2at.sum _ fun l _ => D2at.sum _ fun W _ => (d2at_const _ _).mul
          ((nice_Fn W l).d2 φ f 0))) (d2at_const _ _))
    exact ((Nice.sum _ fun x hx => (B.nice_Vt x).mono (singleton_subset_iff.2 hx)).neg :
      F.Nice (kids L {l}) fun φ => -∑ x ∈ kids L {l}, B.Vt x φ).d2 φ f 0
  simp only [hform]
  rw [J_neg]
  have h2 := J_smul_le (((∏ l ∈ Z, Real.exp (B.E0 l))⁻¹ : ℝ) : ℂ) hd
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0] at h2
  have hG := F.prod_G_nonneg Z φ
  have h4 : (4 : ℝ) ^ Z.card ≤ 4 ^ 8 := pow_le_pow_right₀ (by norm_num) h8
  have hR0 : 0 < R := by linarith
  rw [card_singleton, pow_one] at h1
  calc _ ≤ _ := h2
    _ ≤ 2 ^ 8 * (7 * (4 ^ 8 * ∏ l ∈ Z, F.G l φ) * (2 / R)) := by
        refine mul_le_mul c1 (h1.trans ?_) (J_nonneg _ _) (by norm_num)
        gcongr
    _ = _ := by ring

/-- 其余的主项（大的，或伸到 `Ω_{i+1}` 之外的聚合物）。 -/
theorem tX_bad (h : Levels L Om) (hE : B.Est κ₀ cP R) (hcP : 0 ≤ cP) (hX : X ∈ polys (tl L Om i))
    (hw : F.Bd X (w X) A) (hA : 0 ≤ A) :
    F.Bd (X.image (cls L Om i)) (B.tX Om V0 i w X (X.image (cls L Om i)))
      (2 ^ (X.image (cls L Om i) ∩ act Om (i + 1)).card * ((2 ^ Dg L) ^ (X \ fz L Om i).card * A)) := by
  set Z := X.image (cls L Om i) with hZ
  have h1 := fluct_bd (Vo := B.Vv V0) hE (sdV (B := B) h i) h.odd.pos hcP
    (K := fun Y => if Y = X then w X else 0) (k := fun Y => if Y = X then A else 0) ?_ ?_
    (𝒞 := {Sum.inl X}) ?_ ?_
  · have h2 : supp (cl (cls L Om i)) ({Sum.inl X} : Finset (Finset Blk ⊕ Blk)) = Z := by
      rw [supp, singleton_biUnion]; rfl
    rw [h2, prod_singleton] at h1
    simp only [wgt_single, w1, Sum.elim_inl, if_true] at h1
    have h3 := (normSys F).smul (∏ l ∈ Z, B.cst ((mg L Om i).image (cls L Om i)) l)⁻¹ h1
    have h4 : (fun φ => (∏ l ∈ Z, B.cst ((mg L Om i).image (cls L Om i)) l)⁻¹ *
        (𝔼 (B.N i) (KS (B.N i) (B.cells Om i) (fun Y => if Y = X then w X else 0) φ X) *
          wt (vS (mg L Om i) B.Vt (B.Vv V0) φ) (units (cls L Om i) (tl L Om i) Z \ X))) =
        B.tX Om V0 i w X Z := by
      funext φ
      rw [tX]
      congr 3
      funext ω
      simp only [KS, if_true]
    rw [h4] at h3
    refine (normSys F).mono h3 (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [abs_inv, abs_of_pos (prod_pos fun l _ => by
      unfold cst; split_ifs; exacts [Real.exp_pos _, one_pos]), image_mg h i, ← prod_inv_distrib]
    calc _ ≤ ∏ l ∈ Z, (if l ∈ act Om (i + 1) then (2 : ℝ) else 1) := by
          refine prod_le_prod (fun l _ => ?_) fun l _ => ?_
          · unfold cst; split_ifs <;> positivity
          · unfold cst; split_ifs
            · rw [← Real.exp_neg]
              have h5 := (abs_le.1 (hE.B12 l)).1
              calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
                _ = 2 := exp_log2
            · rw [inv_one]
      _ = _ := by
          rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter]
  · intro Y hY
    by_cases hYX : Y = X
    · subst hYX; simpa using hw
    · simp only [if_neg hYX]; exact (normSys F).zero Y
  · intro Y; split_ifs; exacts [hA, le_rfl]
  · exact singleton_subset_iff.2 (by simpa using hX)
  · have h1 : ({Sum.inl X} : Finset (Finset Blk ⊕ Blk)).toLeft = {X} := by ext Y; simp
    have h2 : ({Sum.inl X} : Finset (Finset Blk ⊕ Blk)).toRight = ∅ := by ext i; simp
    refine ⟨⟨fun a ha b hb hne => ?_, by rw [h2]; exact disjoint_empty_left _⟩, by rw [h2]; exact empty_subset _⟩
    rw [h1, mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hne

end Bulk

end

end Flow

end ConformalPhi4
