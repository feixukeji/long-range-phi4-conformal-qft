/-
**引理 9.7(b)** 在真正的光滑场上：标架与标度条件由 `Frame97.lean` 给出，收缩因子是 `C · L^{-(7-ε)/2}`。
-/
import ConformalPhi4.Frame97

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound Bulk

open Classical in
section

variable {P : CPar} {L : ℕ} {hL : Odd L} {B : Bulk (fld P L hL)} {Om : ℕ → Finset (Fin 3 → ℤ)}
  {V0 : Blk → Sm → ℝ} {x₀ : Blk} {κ₀ cP R K₀ K₆ M₁ n ε : ℝ} {i : ℕ}
  {w : Finset Blk → Sm → ℝ} {ω : Finset Blk → ℝ}

attribute [local irreducible] Dg

/-- 位置为原点的块是它上面一层的块的中心子块。 -/
lemma mid_zero (hL : 0 < L) {y : Blk} (hy : y.pos = 0) (k : Fin 3) :
    y.pos k = L * (up (L := L) y).pos k := by
  have h1 : par L y.pos = 0 := by
    have h2 := par_mul hL (0 : Fin 3 → ℤ)
    have h3 : (fun i => (L : ℤ) * (0 : Fin 3 → ℤ) i) = 0 := by funext i; simp
    rw [h3] at h2; rw [hy, h2]
  change y.pos k = L * par L y.pos k
  rw [h1, hy]; simp

/-- `λ²δ² = 2025 L^{-(7-ε)/2}`。 -/
lemma lam_delta (hL : 0 < L) (hd : P.dφ = (3 - ε) / 4) :
    (((L : ℝ) ^ P.dφ)⁻¹) ^ 2 * (45 / (L : ℝ)) ^ 2 = 2025 * (L : ℝ) ^ (-((7 - ε) / 2)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have e1 : (((L : ℝ) ^ P.dφ)⁻¹) ^ 2 = (L : ℝ) ^ (-(2 * P.dφ)) := by
    rw [← Real.rpow_neg hL'.le, ← Real.rpow_natCast, ← Real.rpow_mul hL'.le]; congr 1; push_cast; ring
  have e2 : (45 / (L : ℝ)) ^ 2 = 2025 * (L : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hL'.le, div_pow, div_eq_mul_inv]; norm_num
  rw [e1, e2, mul_left_comm, ← Real.rpow_add hL']
  congr 2; rw [hd]; ring

/-- `λ² ≤ δ ≤ 1`。 -/
lemma lam_le_delta (hL : 180 ≤ L) (hd : 1 / 2 ≤ P.dφ) :
    (((L : ℝ) ^ P.dφ)⁻¹) ^ 2 ≤ 45 / (L : ℝ) ∧ 45 / (L : ℝ) ≤ 1 := by
  have h180 : (180 : ℝ) ≤ L := by exact_mod_cast hL
  have hL' : (0 : ℝ) < L := by linarith
  refine ⟨?_, by rw [div_le_one hL']; linarith⟩
  have h1 : (L : ℝ) ≤ ((L : ℝ) ^ P.dφ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL'.le]
    calc (L : ℝ) = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  rw [inv_pow]
  calc _ ≤ (L : ℝ)⁻¹ := inv_anti₀ hL' h1
    _ ≤ _ := by rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (inv_pos.2 hL').le (by norm_num)

/-- **引理 9.7(b)（光滑场，`h` 范数）。** 场的标度维数是 `Δ = (3-ε)/4`，插入 `w` 是偶的，锚块在原点。则
`𝓛⁰w = relP + 𝓑w`，`relP` 支在以原点为中心的一个新块上，是多项式 `∑_X p_X` 乘这个块的权，
`p_X = c₀ + c₂ φ(0)² + ∑_μ c_{2μ} φ(0)∂_μφ(0) + c₄ φ(0)⁴`（以 `h` 为单位），系数以常数乘 `ω(X)` 为界；
`𝓑w` 的范数 `≤ C L^{-(7-ε)/2} ‖w‖`，`C = 2025 C₉₇ K₆ + 1` 与 `L`、`ε` 无关。 -/
theorem lemma_9_7_b_sm (h : Levels L Om) (hE : B.Est κ₀ cP R) (hT : B.EstT ((L : ℝ) ^ P.dφ)⁻¹ K₀)
    (h6 : B.Est6 K₆) (hcP : 0 ≤ cP) (hd : P.dφ = (3 - ε) / 4) (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hM : (L : ℝ) ^ 4 * (Real.exp 4 * 2 ^ Dg L) ^ 217 ≤ M₁)
    (hw : InsF (fld P L hL) Om x₀ M₁ i w ω n) (hev : ∀ X φ, w X (-φ) = w X φ) (hn : 0 ≤ n)
    (hy : yv L Om x₀ i ∈ mg L Om i) (hy0 : (yv L Om x₀ i).pos = 0) :
    (∀ Z φ, B.LL0 Om V0 x₀ i w Z φ = B.relP Om x₀ (frm P L hL (yv L Om x₀ i)) i w Z φ +
      B.Brest Om V0 x₀ (frm P L hL (yv L Om x₀ i)) i w Z φ) ∧
    (∃ ω' : Finset Blk → ℝ,
      (∀ Z, (fld P L hL).Bd Z (B.Brest Om V0 x₀ (frm P L hL (yv L Om x₀ i)) i w Z) (ω' Z)) ∧
      ∑ Z ∈ (tl L Om (i + 1)).powerset.filter (fun Z => yv L Om x₀ (i + 1) ∈ Z),
        gw (γl Om M₁ (i + 1)) Z * ω' Z ≤ (2025 * C97 * K₆ + 1) * (L : ℝ) ^ (-((7 - ε) / 2)) * n) ∧
    ∀ X ∈ Sg L Om x₀ i,
      |Frame.c₀ (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X)| ≤ 2 ^ 16 * ω X ∧
      |(frm P L hL (yv L Om x₀ i)).c₂ (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X)| ≤ 2 ^ 33 * ω X ∧
      (∀ ν, |(frm P L hL (yv L Om x₀ i)).cx (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X) ν| ≤ 2 ^ 41 * ω X) ∧
      |(frm P L hL (yv L Om x₀ i)).c₄ (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X)| ≤ 2 ^ 50 * ω X := by
  have hL0 : 0 < L := hL.pos
  have h180 : (180 : ℝ) ≤ L := by exact_mod_cast h.large
  have hL' : (0 : ℝ) < L := by linarith
  have hmid := mid_zero hL0 hy0
  obtain ⟨d1, d2⟩ := lam_le_delta (P := P) h.large (by rw [hd]; linarith)
  have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have key : ∀ q : ℝ, 0 ≤ q → (L : ℝ) ^ 4 * q ≤ M₁ → q ≤ M₁ := fun q hq h1 =>
    (le_mul_of_one_le_left hq hL4).trans h1
  have hq0 : 0 ≤ (Real.exp 4 * 2 ^ Dg L) ^ 217 := pow_nonneg (mul_nonneg (Real.exp_pos 4).le (pow_nonneg zero_le_two _)) _
  obtain ⟨a1, a2, a3, a4⟩ := Bulk.lemma_9_7_b (V0 := V0) (Fr := frm P L hL (yv L Om x₀ i)) h hE hT h6 hcP
    (key _ hq0 hM) (by positivity) d2 d1 hw hev hy hmid
    fun x hx hd => frm_sc P L hL hmid hx hd
  refine ⟨a1, ⟨_, a2, a3.trans (mul_le_mul_of_nonneg_right ?_ hn)⟩, a4⟩
  rw [lam_delta hL0 hd]
  have hθ : θw (2 ^ Dg L) M₁ ≤ (L : ℝ) ^ (-((7 - ε) / 2)) := by
    have gen : ∀ q : ℝ, 0 < q → (L : ℝ) ^ 4 * q ≤ M₁ → q / M₁ ≤ (L : ℝ) ^ (-((7 - ε) / 2)) := fun q hq h1 => by
      have hM0 : 0 < M₁ := lt_of_lt_of_le (by positivity) h1
      have h2 : q / M₁ ≤ (L : ℝ) ^ (-4 : ℝ) := by
        rw [div_le_iff₀ hM0, Real.rpow_neg hL'.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        have : (L : ℝ) ^ (4 : ℝ) = (L : ℝ) ^ 4 := by norm_cast
        rw [this]; linarith
      exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    exact gen _ (pow_pos (mul_pos (Real.exp_pos 4) (pow_pos zero_lt_two _)) _) hM
  calc _ ≤ (L : ℝ) ^ (-((7 - ε) / 2)) + C97 * K₆ * (2025 * (L : ℝ) ^ (-((7 - ε) / 2))) :=
        add_le_add hθ le_rfl
    _ = _ := by ring

end

end FC

end Flow

end ConformalPhi4
