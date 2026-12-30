import ConformalPhi4.WardMain

open Finset
namespace ConformalPhi4.Flow.Bulk

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound
open Classical

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L} {B : Bulk F}
  {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R lam K₀ M₁ n A u : ℝ} {i : ℕ}
  {w : Finset Blk → 𝔽 → ℝ} {ω : Finset Blk → ℝ}

attribute [local irreducible] Dg

/-- 引理 9.3 的主项 h 界。u=2^10 时每个输出块至少多得 2^10。 -/
theorem LL0_weighted (h : Levels L Om) (hE : B.Est κ₀ cP R) (hT : B.EstT lam K₀)
    (hcP : 0 ≤ cP) (hu : 1 ≤ u) (hm : (Real.exp 4 * (u^2 * 2 ^ Dg L)) ^ 217 ≤ M₁)
    (hw : InsF F Om x₀ M₁ i w ω n) (hy : yv L Om x₀ i ∈ mg L Om i)
    (ha : ∀ X, ω X ≠ 0 → u = 1 ∨ X ⊆ act Om i) :
    localBound F Om x₀ (u*M₁) (i+1) (B.LL0 Om V0 x₀ i w)
      ((u^16 * (2^16 * K₀) + θw (u^2 * 2^Dg L) M₁) * n) := by
  have hk := zero_le_one.trans hT.K₀_ge
  have eq := funext fun Z => funext fun φ =>
    LL0_split (B := B) (Om := Om) (V0 := V0) (x₀ := x₀) (i := i) hw.conn Z φ
  rw [eq]
  refine main_sum h hE hcP hu hm hw hy ha (B.tX Om V0 i w) (by positivity) fun X hx => ?_
  obtain ⟨hp,hxy,hx,h8,hc⟩ := mem_filter.1 hx
  exact tX_small h hE hT hx h8 hc (hw.bd X hp hxy) (hw.num.nonneg X)

/-- 小聚合物上提出常数，乘完整粗块的背景权及归一化因子。 -/
noncomputable def constantPart (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ))
    (x₀ : Blk) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) = Z),
    B.aX Om i w X * ((∏ l ∈ Z, Real.exp (B.E0 l))⁻¹ * Real.exp (-∑ x ∈ kids L Z, B.Vt x φ))

/-- 引理 9.7(a) 的一般情形，λ 由 EstT 给定。 -/
theorem lemma_9_7_a (h : Levels L Om) (hE : B.Est κ₀ cP R) (hT : B.EstT lam K₀)
    (hcP : 0 ≤ cP) (hm : (Real.exp 4 * 2 ^ Dg L) ^ 217 ≤ M₁)
    (hw : InsF F Om x₀ M₁ i w ω n) (hy : yv L Om x₀ i ∈ mg L Om i) :
    localBound F Om x₀ M₁ (i+1) (B.LL0 Om V0 x₀ i w - B.constantPart Om x₀ i w)
      ((2^33 * K₀ * lam + θw (2 ^ Dg L) M₁) * n) ∧
    ∀ X ∈ Sg L Om x₀ i, |B.aX Om i w X| ≤ 2^16 * ω X := by
  have hk := zero_le_one.trans hT.K₀_ge
  have hl := hT.lam_pos
  constructor
  · have h1 := main_sum (V0 := V0) h hE hcP (u := 1) le_rfl (by simpa using hm) hw hy
      (fun _ _ => Or.inl rfl) (fun X _ => B.GX Om i w X) (A := 2^33*K₀*lam) (by positivity)
      (fun X hX => by
        obtain ⟨hp,hxy,hx,h8,hc⟩ := mem_filter.1 hX
        exact GX_bd h hE hT hx h8 hc (hw.bd X hp hxy) (hw.num.nonneg X))
    simp only [one_pow, one_mul] at h1
    convert h1 using 1
    funext Z φ
    simp only [Pi.sub_apply, LL0_split hw.conn, constantPart]
    rw [add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun X hx => ?_
    obtain ⟨hp,rfl⟩ := mem_filter.1 hx
    rw [tX_good h i w (mem_filter.1 hp).2.2.1, errZ]
    ring
  · intro X hX
    obtain ⟨hp,hxy,hx,h8,_⟩ := mem_filter.1 hX
    exact aX_le hT hx h8 (hw.bd X hp hxy) (hw.num.nonneg X)

end ConformalPhi4.Flow.Bulk
