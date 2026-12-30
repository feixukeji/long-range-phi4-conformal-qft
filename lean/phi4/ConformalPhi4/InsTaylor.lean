/-
主项的收缩（引理 9.7(a)，一阶的形式）。

`Bulk.EstT λ K₀` 是所需的附加前提，都由附录 B 推出：
* `scale`：`C²` 半范数的标度，`‖f_{L⁻¹}‖_{C²} ≤ L^{-Δ} ‖f‖_{C²}`，`λ = L^{-Δ}`；
* `B1h`：B1 与标度给出的余地（`G_{3κ}(X, φ_{L⁻¹}) ≤ G_{κ/2}(L⁻¹X, φ)`，`L` 大）；
* `B23`：B3（用于新块的可测子集）与 B2(ii)，`K₀` 与 `L`、`ε` 无关；
* `Vt0`：`φ = 0` 处的势是小的常数。

结论 `good_bd`：小集 `X ⊂ Ω_{i+1}` 的主项减去常数 `a_X` 乘新的权之后，范数 `≤ 2^33 K₀ λ ω(X)`，常数与 `L` 无关。
-/
import ConformalPhi4.InsFlow
import ConformalPhi4.NumIns
import Mathlib.Analysis.Calculus.MeanValue

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L}

/-- 主项收缩所用的附加前提。 -/
structure Bulk.EstT (B : Bulk F) (lam K₀ : ℝ) : Prop where
  lam_pos : 0 < lam
  lam_le : lam ≤ 1
  K₀_ge : 1 ≤ K₀
  scale : ∀ x f, F.p x f ≤ lam * F.p (up (L := L) x) f
  Q0 : ∀ x, F.Q x 0 = 0
  B1h : ∀ i, (B.N i).RegBound fun X φ =>
    2 ^ X.card * Real.exp (∑ l ∈ X.image (up (L := L)), F.Q l φ / 2)
  B23 : ∀ i Z, IsPoly L (i + 1) Z → Z.card ≤ 8 → ∀ W ⊆ kids L Z, W.card ≤ 8 → ∀ l ∈ Z, ∀ φ f,
    (∀ l ∈ Z, F.p l f ≤ 1) →
    J (fun s : ℝ => ((Real.exp (-∑ x ∈ kids L Z \ W, B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 *
      (1 + F.p l φ) ≤ K₀ * Real.exp (∑ l ∈ Z, F.Q l φ / 2)
  Vt0 : ∀ x, |B.Vt x 0| ≤ Real.log 2

/-! ### 对涨落场积分 -/

section int

variable {i : ℕ} {N : Noise F i} {S : Finset N.C}

/-- 单个活动度对涨落场的积分。 -/
noncomputable def kS (N : Noise F i) (S : Finset N.C) (a : 𝔽 → ℝ) (φ : 𝔽) : ℝ :=
  ∫ ω, a (N.fs S ω + φ) ∂N.P

theorem kS_bd {c : Finset Blk → 𝔽 → ℝ} (hBh : N.RegBound c) {X : Finset Blk}
    (hX : ∀ x ∈ X, x.lev = i) {a : 𝔽 → ℝ} {A : ℝ} (ha : F.Bd X a A) (hA : 0 ≤ A) :
    F.Nice X (kS N S a) ∧ ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) →
      J (fun s : ℝ => ((kS N S a (φ + s • f) : ℝ) : ℂ)) 0 ≤ A * c X φ := by
  have hreg := fun φ => hBh.all N S hX φ
  have hJ : ∀ ω φ f, (∀ x ∈ X, F.p x f ≤ 1) → ∀ t,
      J (fun s : ℝ => ((a (N.fs S ω + (φ + s • f)) : ℝ) : ℂ)) t ≤
        A * Real.exp (F.E X (N.fs S ω) (φ + t • f)) := by
    intro ω φ f hf t
    have h1 := ha.line hf (N.fs S ω + φ) t
    simp only [add_assoc] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [← prod_Gh]
    exact prod_le_prod (fun x _ => (F.G_pos _ _).le) fun x _ => F.G_le_Gh _ _ _
  have hmg : Measurable fun r : 𝔽 × N.Ω => a (N.fs S r.2 + r.1) := by
    have h1 : Measurable fun r : 𝔽 × N.Ω => N.fs S r.2 + r.1 :=
      ((N.fs_meas S).comp measurable_snd).add measurable_fst
    exact ha.1.meas.comp h1
  have hmω : ∀ φ, Measurable fun ω => a (N.fs S ω + φ) := fun φ => by
    have h1 : Measurable fun ω : N.Ω => N.fs S ω + φ := (N.fs_meas S).add_const φ
    exact ha.1.meas.comp h1
  have hmωc : ∀ φ, Measurable fun ω => ((a (N.fs S ω + φ) : ℝ) : ℂ) := fun φ =>
    (hmω φ).complex_ofReal
  have hd2 : ∀ φ f, ∀ ω t, D2at (fun s : ℝ => ((a (N.fs S ω + (φ + s • f)) : ℝ) : ℂ)) t :=
    fun φ f ω t => by simpa only [add_assoc] using ha.1.d2 (N.fs S ω + φ) f t
  have hcast : ∀ φ f, (fun s : ℝ => ((kS N S a (φ + s • f) : ℝ) : ℂ)) =
      fun s : ℝ => ∫ ω, ((a (N.fs S ω + (φ + s • f)) : ℝ) : ℂ) ∂N.P := fun φ f =>
    funext fun s => integral_ofReal.symm
  have hdom : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → ∀ t₀ : ℝ, ∃ b : N.Ω → ℝ, Integrable b N.P ∧
      ∀ ω, ∀ t ∈ Metric.ball t₀ 1,
        J (fun s : ℝ => ((a (N.fs S ω + (φ + s • f)) : ℝ) : ℂ)) t ≤ b ω := by
    intro φ f hf t₀
    refine ⟨fun ω => A * (Real.exp (F.E X (N.fs S ω) (φ + (t₀ - 1) • f)) +
        Real.exp (F.E X (N.fs S ω) (φ + (t₀ + 1) • f))),
      ((hreg _).1.add (hreg _).1).const_mul _, fun ω t ht => (hJ ω φ f hf t).trans ?_⟩
    have ht' : |t - t₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at ht
    exact mul_le_mul_of_nonneg_left (E_line X _ φ f ht') hA
  refine ⟨⟨fun φ ψ hφ => ?_, ?_, ?_⟩, fun φ f hf => ?_⟩
  · refine integral_congr_ae (Eventually.of_forall fun ω => ha.1.loc _ _ fun x hx => ?_)
    rw [add_sub_add_left_eq_sub]; exact hφ x hx
  · exact (hmg.stronglyMeasurable.integral_prod_right' (ν := N.P)).measurable
  · refine sm_int (F := F) X (a := fun ω φ => a (N.fs S ω + φ)) (fun ω => (nice_shift ha.1 _).sm) hmω
      (M := fun ω φ => A * Real.exp (F.E X (N.fs S ω) φ))
      (fun ω φ f hf => by simpa only [zero_smul, add_zero] using hJ ω φ f hf 0) fun φ T q₀ => ?_
    exact ⟨fun ω => A * ∑ b, Real.exp (F.E X (N.fs S ω) (φ + T (cor q₀ b))),
      (integrable_finsetSum _ fun b _ => (hreg _).1).const_mul _, fun ω q hq =>
        mul_le_mul_of_nonneg_left (E_sq X _ φ T hq) hA⟩
  · rw [hcast]
    have h1 := J_integral_le (μ := N.P) (fun s => hmωc (φ + s • f)) (hd2 φ f) (hdom φ f hf) 0
      ((hreg φ).1.const_mul A)
      (fun ω => by simpa only [zero_smul, add_zero] using hJ ω φ f hf 0)
    refine h1.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hreg φ).2 hA

end int

/-! ### 一阶 Taylor -/

/-- **一阶 Taylor**：`a(0) = 0` 时，`a` 在标度变换之后缩小 `λ` 倍。 -/
theorem taylor1 {X : Finset Blk} {a : 𝔽 → ℝ} (ha : F.Nice X a) {lam P A : ℝ} (hl : 0 < lam)
    (hl1 : lam ≤ 1) (hP : 0 ≤ P) (hA : 0 ≤ A) {q : 𝔽 → ℝ}
    (hq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ φ, q (t • φ) ≤ q φ)
    (hJ : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) →
      J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤ A * Real.exp (q φ)) (h0 : a 0 = 0) {φ f : 𝔽}
    (hφ : ∀ x ∈ X, F.p x φ ≤ lam * P) (hf : ∀ x ∈ X, F.p x f ≤ lam) :
    J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤ lam * (1 + P) * A * Real.exp (q φ) := by
  have hval : ‖((a φ : ℝ) : ℂ)‖ ≤ lam * P * (A * Real.exp (q φ)) := by
    rcases eq_or_lt_of_le hP with h1 | h1
    · have h2 : a φ = a 0 := ha.loc φ 0 fun x hx => by
        have := hφ x hx
        rw [← h1, mul_zero] at this
        rw [sub_zero]; exact le_antisymm this (apply_nonneg _ _)
      rw [h2, h0, ← h1]; simp
    set μ := lam * P with hμ
    have hμ0 : 0 < μ := mul_pos hl h1
    have hf' : ∀ x ∈ X, F.p x (μ⁻¹ • φ) ≤ 1 := fun x hx => by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hμ0), inv_mul_le_one₀ hμ0]
      exact hφ x hx
    set g : ℝ → ℂ := fun t => ((a (t • φ) : ℝ) : ℂ) with hg
    have hder : ∀ t : ℝ, HasDerivAt g ((μ : ℂ) *
        deriv (fun s : ℝ => ((a (t • φ + s • μ⁻¹ • φ) : ℝ) : ℂ)) 0) t := by
      intro t
      have h2 := (ha.d2 (t • φ) (μ⁻¹ • φ) 0).diff.hasDerivAt
      have h3 : HasDerivAt (fun r : ℝ => μ * (r - t)) μ t := by
        simpa using ((hasDerivAt_id t).sub_const t).const_mul μ
      have h4 : μ * (t - t) = 0 := by ring
      rw [← h4] at h2
      have h5 := h2.scomp t h3
      have h6 : ((fun s : ℝ => ((a (t • φ + s • μ⁻¹ • φ) : ℝ) : ℂ)) ∘ fun r : ℝ => μ * (r - t)) = g := by
        funext r
        simp only [Function.comp, hg]
        congr 2
        rw [smul_smul, ← add_smul]
        congr 1
        field_simp; ring
      rw [h6, h4, Complex.real_smul] at h5
      exact h5
    have h7 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g)
      (C := μ * (A * Real.exp (q φ))) (fun t _ => (hder t).hasDerivWithinAt) fun t ht => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ0]
        refine mul_le_mul_of_nonneg_left ?_ hμ0.le
        refine (norm_deriv_le_J _ _).trans ((hJ _ _ hf').trans ?_)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hq t ht.1 ht.2.le φ)) hA
    simpa [hg, h0] using h7
  have hf'' : ∀ x ∈ X, F.p x (lam⁻¹ • f) ≤ 1 := fun x hx => by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl), inv_mul_le_one₀ hl]
    exact hf x hx
  have h1 := J_scale hl.le hl1 (ha.d2 φ (lam⁻¹ • f))
  have h2 : (fun s : ℝ => ((a (φ + (lam * s) • lam⁻¹ • f) : ℝ) : ℂ)) =
      fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ) := by
    funext s
    rw [smul_smul, mul_comm lam s, mul_assoc, mul_inv_cancel₀ hl.ne', mul_one]
  rw [h2, zero_smul, add_zero] at h1
  have h3 := mul_le_mul_of_nonneg_left (hJ φ _ hf'') hl.le
  calc _ ≤ _ := h1
    _ ≤ lam * P * (A * Real.exp (q φ)) + lam * (A * Real.exp (q φ)) := add_le_add hval h3
    _ = _ := by ring

end

end Flow

end ConformalPhi4
