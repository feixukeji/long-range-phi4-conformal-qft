import ConformalPhi4.WardLocal
import ConformalPhi4.InsContract

/-! 引理 9.3 的 h 余项。用线性性消去输入归一化参数 T，
同时按体预算 β 的倒数选 τ。 -/

open Finset
namespace ConformalPhi4.Flow.Bulk

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound
open Classical

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L} {B : Bulk F}
  {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R β M₁ M a n : ℝ} {i : ℕ}

attribute [local irreducible] Dg

private lemma choose_scales {D E : ℝ} (hd : 0 < D) (he : 0 < E) (hn : 0 < n)
    (hβ : 0 < β) (hs : 2 * D * β ≤ 1) :
    ∃ T τ : ℝ, 0 < T ∧ 0 < τ ∧ D * ((1 + τ) * β + E * (T * n)) ≤ 1 ∧
      ((1 + τ) * β + E * (T * n)) / (τ * T) ≤ 16 * D * E * β * n := by
  let T := (4 * D * E * n)⁻¹
  let τ := (4 * D * β)⁻¹
  have ht : 0 < T := by unfold T; positivity
  have hu : 0 < τ := by unfold τ; positivity
  have h : D * ((1 + τ) * β + E * (T * n)) ≤ 1 := by
    have h' : D * ((1 + τ) * β + E * (T * n)) = D * β + 1/2 := by
      unfold T τ
      field_simp
      ring
    linarith
  refine ⟨T,τ,ht,hu,h,?_⟩
  rw [div_le_iff₀ (mul_pos hu ht)]
  apply le_of_mul_le_mul_left _ hd
  exact h.trans_eq (by unfold T τ; field_simp; ring)

lemma LL0_smul (t : ℝ) (w : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) :
    B.LL0 Om V0 x₀ i (fun X ψ => t * w X ψ) Z φ = t * B.LL0 Om V0 x₀ i w Z φ := by
  rw [LL0_eq, LL0_eq, mul_sum]
  exact sum_congr rfl fun X _ => tX_smul t X Z φ

/-- 局部活动度的逐聚合物界和锚块加权和。 -/
def localBound (F : Fld 𝔽 L) (Om : ℕ → Finset (Fin 3 → ℤ)) (x₀ : Blk)
    (M₁ : ℝ) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (n : ℝ) : Prop :=
  ∃ ω : Finset Blk → ℝ, (∀ X, 0 ≤ ω X) ∧
    (∀ X ∈ polys (tl L Om i), yv L Om x₀ i ∈ X → F.Bd X (w X) (ω X)) ∧
    ∑ X ∈ (tl L Om i).powerset.filter (fun X => yv L Om x₀ i ∈ X), gw (γl Om M₁ i) X * ω X ≤ n

set_option maxHeartbeats 500000 in
/-- 只需控制原像按闭包权求和后的大小，权可与输入界中使用的不同。 -/
theorem LL_rest_mass {E n₀ : ℝ} (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hR : 2 < R)
    (h : Levels L Om) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β)
    (hβ : 0 < β) (hsmall : 2 * Dg L * β ≤ 1) (h0 : x₀ ∈ act Om 0)
    (hy : yv L Om x₀ i ∈ mg L Om i) (w : localActs F Om x₀ i) {ω : Finset Blk → ℝ}
    (hw : InsF F Om x₀ M₁ i w ω n₀) (hn : 0 < n) (he : 0 < E)
    (hmass : massY L Om (2 ^ Dg L) M₁ i (yv L Om x₀ i) ω ≤ E * n) :
    localBound F Om x₀ M₁ (i+1) (B.LL Om V0 x₀ i w - B.LL0 Om V0 x₀ i w)
      (16 * Dg L * E * β * n) := by
  have hd := zero_lt_one.trans_le (one_le_Dg (L := L))
  obtain ⟨T,τ,hT,hτ,hD,hout⟩ := choose_scales hd he hn hβ hsmall
  have hκ := hs.s156.κ_nonneg
  have hcP := hs.s156.p_nonneg
  have hρ := hs.s156.ρ_nonneg
  have hC := zero_le_one.trans hs.C_ge
  have hω := hw.num
  have hTn : InsN L Om M₁ i (yv L Om x₀ i) (fun X => T * ω X) (T * n₀) := by
    refine ⟨fun X => mul_nonneg hT.le (hω.nonneg X), fun X hX => ?_, fun X x hx h1 h2 => ?_, ?_⟩
    · simp only [hω.conn X hX, mul_zero]
    · simp only [hω.lev0 X x hx h1 h2, mul_zero]
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hω.sum hT.le)
      rw [mul_sum]; exact sum_congr rfl fun X _ => by ring
  let k := kI' L Om κ₀ (2 ^ Dg L) cP (ρR R) i (yv L Om x₀ i) (1+τ) (fun X => T * ω X)
  have hk0 := kI_nonneg (y := yv L Om x₀ i) (c := 1+τ) (by linarith)
    (fun X => mul_nonneg hT.le (hω.nonneg X)) (ks_nonneg (L := L) (Om := Om) hκ hC hcP hρ i)
  have hk (Z) : 0 ≤ k Z :=
    kNew_nonneg hC (mul_nonneg (by linarith) hcP) (mul_nonneg (by linarith) hρ) hk0 Z
  refine ⟨fun Z => k Z / (τ*T), fun Z => div_nonneg (hk Z) (mul_pos hτ hT).le, ?_, ?_⟩
  · intro Z hZ hz
    have h1 := LL_rest hE hcP hR h h0 i
      (kI1_nonneg (L := L) (x₀ := x₀) (Om := Om) (i := i) hκ hcP hR hT hw.num.nonneg)
      (Kh_bd (V0 := V0) hB hE hκ hcP hR h hT hw) hτ hZ
    have h2 := (normSys F).smul T⁻¹ h1
    rw [abs_of_pos (inv_pos.mpr hT)] at h2
    have h3 : kb' (yv L Om x₀ i) τ (kI (yv L Om x₀ i) 1 (fun X => T * ω X)
        (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i)) =
        kI (yv L Om x₀ i) (1 + τ) (fun X => T * ω X) (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i) := by
      funext X
      unfold kb' kI
      split_ifs
      · rfl
      · rw [one_mul]
    rw [h3] at h2
    have heq (φ : 𝔽) :
        B.LL Om V0 x₀ i (fun X ψ => T * w.val X ψ) Z φ = T * B.LL Om V0 x₀ i w Z φ := by
      change B.LL Om V0 x₀ i (T • w.val) Z φ = _
      simpa using LL_linear (V0 := V0) hB hE hκ hcP hR h h0 w w T 0 hz φ
    simp only [heq, LL0_smul, ← mul_sub, inv_mul_cancel_left₀ hT.ne'] at h2
    refine (normSys F).mono h2 (le_of_eq ?_)
    change T⁻¹ * (k Z / τ) = k Z / (τ*T)
    ring
  · have hy1 : yv L Om x₀ (i + 1) ∈ act Om (i + 1) := by
      rw [yv, ← image_mg h i]; exact mem_image_of_mem _ hy
    have hm : massY L Om (2 ^ Dg L) M₁ i (yv L Om x₀ i) (fun X => T * ω X) ≤ E * (T * n) := by
      rw [mul_left_comm E]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hmass hT.le)
      rw [massY, massY, mul_sum]
      exact sum_congr rfl fun X _ => by ring
    have hb := ins_num_act h hs hβ.le i hTn (c := 1+τ) (by linarith) hm hD hy1
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact (div_le_div_of_nonneg_right hb (mul_pos hτ hT).le).trans hout

/-- 引理 9.3，活动锚块的 h 余项，使用 §15 的权。n 是任意严格正的上界。 -/
theorem LL_rest_weighted (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hR : 2 < R)
    (h : Levels L Om) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β)
    (hβ : 0 < β) (hsmall : 2 * Dg L * β ≤ 1) (h0 : x₀ ∈ act Om 0)
    (hy : yv L Om x₀ i ∈ mg L Om i) (w : localActs F Om x₀ i) {ω : Finset Blk → ℝ}
    (hw : InsF F Om x₀ M₁ i w ω n) (hn : 0 < n) :
    localBound F Om x₀ M₁ (i+1) (B.LL Om V0 x₀ i w - B.LL0 Om V0 x₀ i w)
      (16 * Dg L * (Real.exp 4 * 2 ^ Dg L) ^ 8 * β * n) := by
  exact LL_rest_mass hB hE hR h hs hβ hsmall h0 hy w hw hn (by positivity)
    (massY_le h hs.C_ge hs.MB (mg_act hy) hw.num)

end ConformalPhi4.Flow.Bulk
