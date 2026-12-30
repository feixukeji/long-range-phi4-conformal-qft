/-
插入的一步：提出常数并收缩（引理 15.7 证明中的“收缩”一步，(10.2)）。

`InsF i w ω n`：第 `i` 层的插入 `w`，数值界 `ω`，加权和 `≤ n`。
* `step_contract`：锚块要合并时，`w ↦ (w', a)`，`∫ InsZ_i(w) = c_E (InsZ_{i+1}(w') + a 𝒵_{i+1})`，
  `n' ≤ θ n + 余项`，`|a| ≤ 2^16 n`；
* `step_plain`：不提取常数的一步。
-/
import ConformalPhi4.InsUnit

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

variable (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ) (x₀ : Blk)

/-- 含锚块、含于 `Ω_{i+1}` 的小的连通集。 -/
noncomputable def Sg (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (x₀ : Blk) (i : ℕ) : Finset (Finset Blk) :=
  (polys (tl L Om i)).filter fun X => yv L Om x₀ i ∈ X ∧ X ⊆ mg L Om i ∧ X.card ≤ 8 ∧ Conn (Tch L) X

/-- 其余的含锚块的连通集。 -/
noncomputable def Sb (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (x₀ : Blk) (i : ℕ) : Finset (Finset Blk) :=
  (polys (tl L Om i)).filter fun X => yv L Om x₀ i ∈ X ∧ Conn (Tch L) X ∧
    ¬ (X ⊆ mg L Om i ∧ X.card ≤ 8)

/-- 这一步提出的常数。 -/
noncomputable def dc (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) : ℝ := ∑ X ∈ Sg L Om x₀ i, B.aX Om i w X

/-- 不提取常数的一步。`T` 只是归一化常数。 -/
noncomputable def wN (i : ℕ) (T : ℝ) (w : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  if Z ∈ polys (tl L Om (i + 1)) then T⁻¹ * B.LL Om V0 x₀ i (fun X φ => T * w X φ) Z φ else 0

/-- 提出常数之后的插入。 -/
noncomputable def wS (i : ℕ) (T : ℝ) (w : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  if Z ∈ polys (tl L Om (i + 1)) then T⁻¹ * B.LL Om V0 x₀ i (fun X φ => T * w X φ) Z φ -
    ∑ X ∈ Sg L Om x₀ i, B.aX Om i w X * B.unitF Om V0 (i + 1) (X.image (up (L := L))) Z φ else 0

/-- 第 `i` 层的插入及其界。 -/
structure InsF (F : Fld 𝔽 L) (Om : ℕ → Finset (Fin 3 → ℤ)) (x₀ : Blk) (M₁ : ℝ) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (ω : Finset Blk → ℝ) (n : ℝ) : Prop where
  num : InsN L Om M₁ i (yv L Om x₀ i) ω n
  bd : ∀ X ∈ polys (tl L Om i), yv L Om x₀ i ∈ X → F.Bd X (w X) (ω X)
  off : ∀ X, X ∉ polys (tl L Om i) → w X = 0
  conn : ∀ X, ¬ Conn (Tch L) X → w X = 0

variable {B Om V0 x₀} {κ₀ cP R lam K₀ M₁ M a β n T τ : ℝ} {i : ℕ} {w : Finset Blk → 𝔽 → ℝ}
  {ω : Finset Blk → ℝ}

attribute [local irreducible] Dg

/-! ### 精确的一步 -/

lemma InsZ_smul (h : Levels L Om) (h0 : x₀ ∈ act Om 0) (i : ℕ) (T : ℝ) (w : Finset Blk → 𝔽 → ℝ)
    (φ : 𝔽) : B.InsZ Om V0 x₀ i (fun X φ => T * w X φ) φ = T * B.InsZ Om V0 x₀ i w φ := by
  rw [InsZ_eq h h0, InsZ_eq h h0, mul_sum]
  exact sum_congr rfl fun X _ => by ring

lemma InsZ_congr (h : Levels L Om) (h0 : x₀ ∈ act Om 0) (i : ℕ) {w w' : Finset Blk → 𝔽 → ℝ} (φ : 𝔽)
    (hw : ∀ X ∈ polys (tl L Om i), w X φ = w' X φ) :
    B.InsZ Om V0 x₀ i w φ = B.InsZ Om V0 x₀ i w' φ := by
  rw [InsZ_eq h h0, InsZ_eq h h0]
  exact sum_congr rfl fun X hX => by rw [hw X (mem_filter.1 hX).1]

/-- `T w` 与体的活动度合起来的界。 -/
lemma Kh_bd (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (hT : 0 < T) (hw : InsF F Om x₀ M₁ i w ω n) :
    ∀ X ∈ polys (tl L Om i), F.Bd X (B.Kh Om V0 x₀ i (fun X φ => T * w X φ) X)
      (kI (yv L Om x₀ i) 1 (fun X => T * ω X) (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i) X) := by
  intro X hX
  unfold Kh kI
  split_ifs with h1
  · have h2 := (normSys F).smul T (hw.bd X hX h1)
    rwa [abs_of_pos hT] at h2
  · rw [one_mul]; exact Kv_bd hB hE hκ hcP hR h i X hX

lemma kI1_nonneg (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R) (hT : 0 < T)
    (hω : ∀ X, 0 ≤ ω X) (X : Finset Blk) :
    0 ≤ kI (yv L Om x₀ i) 1 (fun X => T * ω X) (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i) X := by
  have hρ : 0 ≤ ρR R := by
    have : 0 < R - 1 := by linarith
    unfold ρR; positivity
  exact kI_nonneg zero_le_one (fun X => mul_nonneg hT.le (hω X))
    (ks_nonneg hκ (pow_nonneg (by norm_num) _) hcP hρ i) X

/-- **不提取常数的一步**，精确公式。 -/
theorem ins_plain (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (h0 : x₀ ∈ act Om 0) (hV0 : ∀ x, F.Nice {x} (V0 x))
    (hV00 : ∀ x ∈ mg L Om 0, V0 x = B.V x) (hT : 0 < T) (hw : InsF F Om x₀ M₁ i w ω n) (φ : 𝔽) :
    ∫ ω, B.InsZ Om V0 x₀ i w ((B.N i).fs (B.cells Om i) ω + φ) ∂(B.N i).P =
      B.cE Om i * B.InsZ Om V0 x₀ (i + 1) (B.wN Om V0 x₀ i T w) φ := by
  have h1 := ins_step hE hcP hR h h0 hV0 hV00 i
    (kI1_nonneg (L := L) (x₀ := x₀) (Om := Om) (i := i) hκ hcP hR hT hw.num.nonneg)
    (Kh_bd (V0 := V0) hB hE hκ hcP hR h hT hw)
    (fun X hX => by funext φ; rw [hw.off X hX]; exact mul_zero T) φ
  simp only [InsZ_smul h h0] at h1
  rw [integral_const_mul] at h1
  have h2 : B.InsZ Om V0 x₀ (i + 1) (B.wN Om V0 x₀ i T w) φ =
      T⁻¹ * B.InsZ Om V0 x₀ (i + 1) (B.LL Om V0 x₀ i fun X φ => T * w X φ) φ := by
    rw [← InsZ_smul h h0]
    exact InsZ_congr h h0 _ _ fun X hX => by rw [wN, if_pos hX]
  rw [h2, ← mul_assoc, mul_comm (B.cE Om i), mul_assoc, ← h1, ← mul_assoc, inv_mul_cancel₀ hT.ne',
    one_mul]

/-- 提出常数前后的关系。 -/
theorem ins_extract (h : Levels L Om) (h0 : x₀ ∈ act Om 0) (hy : yv L Om x₀ i ∈ mg L Om i) (φ : 𝔽) :
    B.InsZ Om V0 x₀ (i + 1) (B.wN Om V0 x₀ i T w) φ =
      B.InsZ Om V0 x₀ (i + 1) (B.wS Om V0 x₀ i T w) φ + B.dc Om x₀ i w * B.ZZ Om V0 (i + 1) φ := by
  have h1 : ∀ X ∈ Sg L Om x₀ i, B.InsZ Om V0 x₀ (i + 1)
      (B.unitF Om V0 (i + 1) (X.image (up (L := L)))) φ = B.ZZ Om V0 (i + 1) φ := by
    intro X hX
    obtain ⟨_, h2, h3, _⟩ := mem_filter.1 hX
    refine InsZ_unit h h0 (i + 1) ((up_act h i h3).trans fun x hx => mem_tl.2 (Or.inr hx)) ?_ φ
    rw [yv, cls_mg hy]; exact mem_image_of_mem _ h2
  have h4 : ∑ X ∈ Sg L Om x₀ i, B.aX Om i w X * B.ZZ Om V0 (i + 1) φ =
      ∑ X ∈ Sg L Om x₀ i, B.aX Om i w X * B.InsZ Om V0 x₀ (i + 1)
        (B.unitF Om V0 (i + 1) (X.image (up (L := L)))) φ :=
    sum_congr rfl fun X hX => by rw [h1 X hX]
  rw [dc, sum_mul, h4]
  simp only [InsZ_eq h h0, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun Z hZ => ?_
  have h2 := (mem_filter.1 hZ).1
  rw [wN, wS, if_pos h2, if_pos h2, sub_mul, sum_mul]
  have h3 : ∀ u v : ℝ, u = u - v + v := fun u v => by ring
  refine (h3 _ _).trans (congrArg _ (sum_congr rfl fun X _ => by ring))

/-! ### 不提取常数时的界 -/

lemma wN_conn (h : Levels L Om) (hw : InsF F Om x₀ M₁ i w ω n) {Z : Finset Blk}
    (hZ : ¬ Conn (Tch L) Z) : B.wN Om V0 x₀ i T w Z = 0 := by
  funext φ
  rw [wN]; split_ifs
  swap
  · rfl
  have h1 : B.LL Om V0 x₀ i (fun X φ => T * w X φ) Z φ = 0 := by
    rw [LL]
    refine Knew_conn (tch_cls h i) (𝔼_zero _) (fun X _ hX => ?_) (fun W hW => (mem_SmA.1 hW).2.1) hZ
    funext ω
    rw [KS, Kh]
    split_ifs
    · rw [hw.conn X hX]; exact mul_zero T
    · rw [Kv_conn h i X hX]; rfl
  rw [h1, mul_zero]; rfl

/-- **不提取常数的一步**：锚块合并时乘常数，不合并时加权和不增。 -/
theorem step_plain (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hR : 2 < R) (h : Levels L Om)
    (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (hβ : 0 ≤ β) (h0 : x₀ ∈ act Om 0) (hT : 0 < T)
    (hw : InsF F Om x₀ M₁ i w ω n) :
    (yv L Om x₀ i ∈ mg L Om i → Dg L * (1 * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * (T * n)) ≤ 1 →
      ∃ ω', InsF F Om x₀ M₁ (i + 1) (B.wN Om V0 x₀ i T w) ω'
        ((1 * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * (T * n)) / T)) ∧
    (yv L Om x₀ i ∉ mg L Om i → Dg L * (1 * β + T * n) ≤ 1 →
      ∃ ω', InsF F Om x₀ M₁ (i + 1) (B.wN Om V0 x₀ i T w) ω' n) := by
  have hκ := hs.s156.κ_nonneg
  have hcP := hs.s156.p_nonneg
  have hC := hs.C_ge
  set y := yv L Om x₀ i with hy
  have hyt : y ∈ tl L Om i := yv_mem h h0 i
  have hTn : InsN L Om M₁ i y (fun X => T * ω X) (T * n) := by
    refine ⟨fun X => mul_nonneg hT.le (hw.num.nonneg X), fun X hX => ?_, fun X x hx h1 h2 => ?_, ?_⟩
    · simp only [hw.num.conn X hX, mul_zero]
    · simp only [hw.num.lev0 X x hx h1 h2, mul_zero]
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw.num.sum hT.le)
      rw [mul_sum]; exact sum_congr rfl fun X _ => by ring
  have hk0 := kI1_nonneg (L := L) (x₀ := x₀) (Om := Om) (i := i) hκ hcP hR hT hw.num.nonneg
  have hρ := hs.s156.ρ_nonneg
  have hkI : ∀ Z, 0 ≤ kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i y 1 (fun X => T * ω X) Z := fun Z =>
    kNew_nonneg (by linarith) (by linarith) (by linarith) hk0 Z
  -- 统一的构造
  have key : ∀ m₀ n', massY L Om (2 ^ Dg L) M₁ i y (fun X => T * ω X) ≤ m₀ →
      Dg L * (1 * β + m₀) ≤ 1 →
      ∑ Z ∈ (tl L Om (i + 1)).powerset.filter (fun Z => yv L Om x₀ (i + 1) ∈ Z),
        gw (γl Om M₁ (i + 1)) Z * kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i y 1 (fun X => T * ω X) Z ≤
          T * n' → ∃ ω', InsF F Om x₀ M₁ (i + 1) (B.wN Om V0 x₀ i T w) ω' n' := by
    intro m₀ n' hm hD hsum
    refine ⟨fun Z => if Conn (Tch L) Z ∧ Z ⊆ tl L Om (i + 1) then
      T⁻¹ * kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i y 1 (fun X => T * ω X) Z else 0,
      ⟨fun Z => ?_, fun Z hZ => ?_, fun Z x hx hx0 _ => ?_, ?_⟩, fun Z hZ hyZ => ?_,
      fun Z hZ => ?_, fun Z hZ => wN_conn h hw hZ⟩
    · split_ifs
      · exact mul_nonneg (inv_nonneg.2 hT.le) (hkI Z)
      · exact le_rfl
    · rw [if_neg fun h1 => hZ h1.1]
    · split_ifs with h1
      · rw [ins_num_lev0 h hs hβ i hTn le_rfl hm hD hx0 h1.2 hx, mul_zero]
      · rfl
    · have h2 : ∑ Z ∈ (tl L Om (i + 1)).powerset.filter (fun Z => yv L Om x₀ (i + 1) ∈ Z),
          gw (γl Om M₁ (i + 1)) Z * (if Conn (Tch L) Z ∧ Z ⊆ tl L Om (i + 1) then
            T⁻¹ * kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i y 1 (fun X => T * ω X) Z else 0) ≤
          T⁻¹ * ∑ Z ∈ (tl L Om (i + 1)).powerset.filter (fun Z => yv L Om x₀ (i + 1) ∈ Z),
            gw (γl Om M₁ (i + 1)) Z *
              kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i y 1 (fun X => T * ω X) Z := by
        rw [mul_sum]
        refine sum_le_sum fun Z _ => ?_
        have h3 : 0 ≤ T⁻¹ * (gw (γl Om M₁ (i + 1)) Z *
            kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i y 1 (fun X => T * ω X) Z) :=
          mul_nonneg (inv_nonneg.2 hT.le) (mul_nonneg (gw_nonneg (one_le_γl hs.M1 _) Z) (hkI Z))
        split_ifs
        · exact le_of_eq (by ring)
        · rw [mul_zero]; exact h3
      refine h2.trans ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hT.le)).trans (le_of_eq ?_))
      rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
    · by_cases hc : Conn (Tch L) Z
      swap
      · rw [wN_conn h hw hc, if_neg fun h1 => hc h1.1]; exact (normSys F).zero Z
      have hZt := (mem_polys.1 hZ).1
      rw [if_pos ⟨hc, hZt⟩]
      have h1 := LL_bd hE hcP hR h h0 i hk0 (Kh_bd (V0 := V0) hB hE hκ hcP hR h hT hw) hZt
      have h2 := (normSys F).smul T⁻¹ h1
      rw [abs_of_pos (inv_pos.2 hT)] at h2
      have h3 : B.wN Om V0 x₀ i T w Z =
          fun φ => T⁻¹ * B.LL Om V0 x₀ i (fun X φ => T * w X φ) Z φ := by
        funext φ; rw [wN, if_pos hZ]
      rw [h3]
      refine (normSys F).mono h2 (le_of_eq ?_)
      rw [kI', one_mul, one_mul]
    · funext φ; rw [wN, if_neg hZ]; rfl
  refine ⟨fun hym hD => ?_, fun hym hD => ?_⟩
  · have hm := massY_le h hC hs.MB (mg_act hym) hTn
    refine key _ _ hm hD ?_
    have h1 := ins_num_act h hs hβ i hTn le_rfl hm hD (x := yv L Om x₀ (i + 1)) (by
      rw [yv, ← image_mg h i]; exact mem_image_of_mem _ hym)
    rwa [mul_div_cancel₀ _ hT.ne']
  · have hm := massY_le_fz h hC hs.MB hym hTn
    refine key _ _ hm hD ?_
    have h1 := ins_num_fz h hs hβ i hyt hym hTn hD
    have h2 : yv L Om x₀ (i + 1) = y := by rw [yv]; exact cls_not_mg hyt hym
    rw [h2]; exact h1

end Bulk

end

end Flow

end ConformalPhi4
