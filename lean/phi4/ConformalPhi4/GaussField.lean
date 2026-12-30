/-
由 Hilbert 空间值的光滑紧支核 `k : ℝ³ → H` 构造光滑的高斯场

  `I ξ (x) = Σ_n ξ_n ⟨b_n, k(x)⟩`，

`b` 是 Parseval 框架，`ξ_n` 是独立的标准正态变量。部分和沿一个子列在一切 `C^m` 中几乎处处收敛；
收敛的集合 `𝒟` 是满测度的线性子空间，`I` 在其上线性。用来实现揭示算法中每个胞腔的场（§15.2）。
-/
import ConformalPhi4.SmDeriv
import ConformalPhi4.RevealTree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Reveal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- 光滑紧支的核。 -/
structure Kr (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  k : E3 → H
  smo : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) k
  cpt : HasCompactSupport k

namespace Kr

/-- 核的偏导数。 -/
noncomputable def D (ν : Fin 3) (K : Kr H) : Kr H where
  k y := fderiv ℝ K.k y (ev ν)
  smo := (K.smo.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  cpt := (K.cpt.fderiv (𝕜 := ℝ)).mono fun y hy => fun h0 => hy (by show fderiv ℝ K.k y (ev ν) = 0; rw [h0]; rfl)

/-- 核的高阶偏导数。 -/
noncomputable def Dw : List (Fin 3) → Kr H → Kr H
  | [], K => K
  | ν :: l, K => (Dw l K).D ν

/-- `x ↦ ⟨v, k(x)⟩`。 -/
noncomputable def tst (K : Kr H) (v : H) : Sm := ⟨fun x => ⟪v, K.k x⟫, contDiff_const.inner ℝ K.smo⟩

lemma tst_apply (K : Kr H) (v : H) (x : E3) : (K.tst v : E3 → ℝ) x = ⟪v, K.k x⟫ := rfl

lemma pd_tst (K : Kr H) (v : H) (ν : Fin 3) : pd ν (K.tst v) = (K.D ν).tst v := by
  ext x
  rw [pd_apply, tst_apply]
  have h1 : HasFDerivAt K.k (fderiv ℝ K.k x) x := (K.smo.differentiable (by simp) x).hasFDerivAt
  have h2 := ((innerSL ℝ v).hasFDerivAt (x := K.k x)).comp x h1
  show fderiv ℝ (fun x => ⟪v, K.k x⟫) x _ = _
  rw [show (fun x => ⟪v, K.k x⟫) = (innerSL ℝ v) ∘ K.k from rfl, h2.fderiv]; rfl

lemma pw_tst (K : Kr H) (v : H) (l : List (Fin 3)) : pw l (K.tst v) = (K.Dw l).tst v := by
  induction l with
  | nil => rfl
  | cons ν l ih => rw [pw_cons, ih, pd_tst]; rfl

lemma tst_cpt (K : Kr H) (v : H) : HasCompactSupport (K.tst v : E3 → ℝ) :=
  K.cpt.mono fun x hx => fun h0 => hx (by show ⟪v, K.k x⟫ = 0; rw [h0, inner_zero_right])

lemma cont (K : Kr H) : Continuous K.k := K.smo.continuous

lemma norm_int (K : Kr H) : Integrable (fun x => ‖K.k x‖) (volume : Measure E3) :=
  K.cont.norm.integrable_of_hasCompactSupport K.cpt.norm

end Kr

/-! ### 有限个坐标的线性函数 -/

/-- `Σ_{n ∈ s} c_n ξ_n`。 -/
noncomputable def fin (s : Finset ℕ) (c : ℕ → ℝ) (ξ : Xc) : ℝ := ∑ n ∈ s, ξ n * c n

/-- 作为有限支的序列。 -/
noncomputable def cut (s : Finset ℕ) (c : ℕ → ℝ) : FS ℕ :=
  ⟨fun n => if n ∈ s then c n else 0, s, fun _ hi => if_neg hi⟩

lemma cut_norm (s : Finset ℕ) (c : ℕ → ℝ) : ‖cut s c‖ ^ 2 = ∑ n ∈ s, c n ^ 2 := by
  rw [FS.norm_sq]; exact Finset.sum_congr rfl fun n hn => by simp only [cut]; rw [if_pos hn]

lemma cut_lin (s : Finset ℕ) (c : ℕ → ℝ) (ξ : Xc) : (cut s c).lin ξ = fin s c ξ :=
  Finset.sum_congr rfl fun n (hn : n ∈ s) => by simp only [cut]; rw [if_pos hn, mul_comm]

lemma fin_meas (s : Finset ℕ) (c : ℕ → ℝ) : Measurable (fin s c) := by unfold fin; fun_prop

lemma fin_exp (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * fin s c ξ)) ∂(stdγ ℕ) = ENNReal.ofReal (Real.exp (t ^ 2 * (∑ n ∈ s, c n ^ 2) / 2)) := by
  obtain ⟨h1, h2⟩ := gau_std (cut s c) t
  rw [cut_norm] at h2
  simp only [cut_lin] at h1 h2
  rw [← h2, ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => (Real.exp_pos _).le)]

/-- `E|X| ≤ 4 σ`。 -/
lemma fin_abs (s : Finset ℕ) (c : ℕ → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (h : ∑ n ∈ s, c n ^ 2 ≤ σ ^ 2) :
    ∫⁻ ξ, ‖fin s c ξ‖ₑ ∂(stdγ ℕ) ≤ ENNReal.ofReal (4 * σ) := by
  have key : ∀ δ : ℝ, 0 < δ → σ ≤ δ → ∫⁻ ξ, ‖fin s c ξ‖ₑ ∂(stdγ ℕ) ≤ ENNReal.ofReal (4 * δ) := by
    intro δ hδ hσδ
    have h1 : ∀ ξ, ‖fin s c ξ‖ₑ ≤ ENNReal.ofReal δ *
        (ENNReal.ofReal (Real.exp (δ⁻¹ * fin s c ξ)) + ENNReal.ofReal (Real.exp (-δ⁻¹ * fin s c ξ))) := fun ξ => by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul hδ.le, Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : |δ⁻¹ * fin s c ξ| ≤ Real.exp (δ⁻¹ * fin s c ξ) + Real.exp (-δ⁻¹ * fin s c ξ) := by
        rcases abs_cases (δ⁻¹ * fin s c ξ) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3]
        · linarith [Real.add_one_le_exp (δ⁻¹ * fin s c ξ), Real.exp_pos (-δ⁻¹ * fin s c ξ)]
        · have := Real.add_one_le_exp (-(δ⁻¹ * fin s c ξ))
          rw [neg_mul]; linarith [Real.exp_pos (δ⁻¹ * fin s c ξ)]
      rw [abs_mul, abs_of_pos (inv_pos.2 hδ)] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at h3
    refine (lintegral_mono h1).trans ?_
    have hm := fin_meas s c
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), fin_exp, fin_exp, neg_sq, ← two_mul]
    have h2 : Real.exp (δ⁻¹ ^ 2 * (∑ n ∈ s, c n ^ 2) / 2) ≤ 2 := by
      have h3 : δ⁻¹ ^ 2 * (∑ n ∈ s, c n ^ 2) ≤ 1 := by
        have : ∑ n ∈ s, c n ^ 2 ≤ δ ^ 2 := h.trans (pow_le_pow_left₀ hσ hσδ 2)
        calc _ ≤ δ⁻¹ ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by field_simp
      have h4 : Real.exp (δ⁻¹ ^ 2 * (∑ n ∈ s, c n ^ 2) / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
      refine h4.trans ?_
      have h5 := Real.add_one_le_exp (-(1 / 2) : ℝ)
      have h6 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc ENNReal.ofReal δ * (2 * ENNReal.ofReal (Real.exp (δ⁻¹ ^ 2 * (∑ n ∈ s, c n ^ 2) / 2))) ≤
        ENNReal.ofReal δ * (2 * ENNReal.ofReal 2) := by gcongr
      _ = ENNReal.ofReal (4 * δ) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hδ.le]
          congr 1; ring
  rcases hσ.eq_or_lt with h0 | h0
  · have h2 : Tendsto (fun δ : ℝ => ENNReal.ofReal (4 * δ)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (4 * σ))) := by
      rw [← h0]
      exact (ENNReal.tendsto_ofReal ((continuous_const.mul continuous_id).tendsto (0 : ℝ))).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun δ hδ => key δ hδ (by rw [← h0]; exact le_of_lt hδ))
  · exact key σ h0 le_rfl

/-- 一维：`E e^{a t²} ≤ 2`，`a ≤ 1/4`。 -/
lemma gauss_sq {a : ℝ} (ha : a ≤ 1 / 4) : ∫⁻ t, ENNReal.ofReal (Real.exp (a * t ^ 2)) ∂(gaussianReal 0 1) ≤ 2 := by
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (1 / 4 * t ^ 2)) := by fun_prop
  refine (lintegral_mono (g := fun t : ℝ => ENNReal.ofReal (Real.exp (1 / 4 * t ^ 2))) fun t =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ha (sq_nonneg t)))).trans ?_
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
  have h1 : ∀ t : ℝ, (gaussianPDF 0 1 * fun t => ENNReal.ofReal (Real.exp (1 / 4 * t ^ 2))) t =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * t ^ 2)) := fun t => by
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3; ring
  simp only [h1]
  have hI : Integrable fun t : ℝ => Real.exp (-(1 / 4) * t ^ 2) := integrable_exp_neg_mul_sq (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _) (ae_of_all _ fun t => by positivity), integral_const_mul, integral_gaussian]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : √(Real.pi / (1 / 4)) = √2 * √(2 * Real.pi) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  rw [h2]
  have h3 : 0 < √(2 * Real.pi) := by positivity
  have h4 : (√(2 * Real.pi))⁻¹ * (√2 * √(2 * Real.pi)) = √2 := by field_simp
  rw [h4]
  calc √2 ≤ √4 := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

/-- `E e^{λ X²} ≤ 2`，`λ σ² ≤ 1/4`。 -/
lemma fin_sq (s : Finset ℕ) (c : ℕ → ℝ) {lam : ℝ} (h0 : 0 ≤ lam) (h : lam * ∑ n ∈ s, c n ^ 2 ≤ 1 / 4) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (lam * fin s c ξ ^ 2)) ∂(stdγ ℕ) ≤ 2 := by
  have hm := fin_meas s c
  have h1 : ∀ u : ℝ, ENNReal.ofReal (Real.exp (lam * u ^ 2)) =
      ∫⁻ t, ENNReal.ofReal (Real.exp (√(2 * lam) * t * u)) ∂(gaussianReal 0 1) := fun u => by
    have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (√(2 * lam) * u)
    have h3 := mgf_id_gaussianReal (μ := 0) (v := 1)
    have h4 := congrFun h3 (√(2 * lam) * u)
    simp only [mgf, id, zero_mul, zero_add, NNReal.coe_one, one_mul] at h4
    have e1 : ∀ t : ℝ, √(2 * lam) * t * u = √(2 * lam) * u * t := fun t => by ring
    simp only [e1]
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun t => (Real.exp_pos _).le), h4, mul_pow, Real.sq_sqrt (by positivity)]
    congr 2; ring
  simp only [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have h2 : ∀ t : ℝ, ∫⁻ ξ, ENNReal.ofReal (Real.exp (√(2 * lam) * t * fin s c ξ)) ∂(stdγ ℕ) =
      ENNReal.ofReal (Real.exp (lam * (∑ n ∈ s, c n ^ 2) * t ^ 2)) := fun t => by
    rw [fin_exp, mul_pow, Real.sq_sqrt (by positivity)]
    congr 2; ring
  simp only [h2]
  exact gauss_sq h

/-! ### 级数的构造 -/

/-- 数据：Parseval 框架与核。 -/
structure GF (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  b : ℕ → H
  par : ∀ v, HasSum (fun n => ⟪b n, v⟫ ^ 2) (‖v‖ ^ 2)
  K : Kr H

namespace GF

variable (G : GF H)

/-- `Σ_{n ∈ s} ξ_n ⟨b_n, k⟩`。 -/
noncomputable def ps (s : Finset ℕ) (ξ : Xc) : Sm := ∑ n ∈ s, ξ n • G.K.tst (G.b n)

lemma pw_ps (s : Finset ℕ) (ξ : Xc) (l : List (Fin 3)) (x : E3) :
    (pw l (G.ps s ξ) : E3 → ℝ) x = fin s (fun n => ⟪G.b n, (G.K.Dw l).k x⟫) ξ := by
  rw [ps, map_sum, fin]
  simp only [map_smul, Kr.pw_tst]
  rw [Submodule.coe_sum, Finset.sum_apply]
  rfl

lemma ps_cpt (s : Finset ℕ) (ξ : Xc) : HasCompactSupport (G.ps s ξ : E3 → ℝ) := by
  refine G.K.cpt.mono fun x hx => fun h0 => hx ?_
  have := G.pw_ps s ξ [] x
  rw [pw_nil] at this
  rw [this, fin]
  exact Finset.sum_eq_zero fun n _ => by
    rw [show (G.K.Dw []).k x = 0 from h0, inner_zero_right, mul_zero]

/-- 尾项的标准差。 -/
noncomputable def tl (v : H) (M : ℕ) : ℝ := √(‖v‖ ^ 2 - ∑ n ∈ Finset.range M, ⟪G.b n, v⟫ ^ 2)

lemma part_le (v : H) (s : Finset ℕ) : ∑ n ∈ s, ⟪G.b n, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := sum_le_hasSum s (fun _ _ => sq_nonneg _) (G.par v)

lemma tl_sq (v : H) (M : ℕ) : G.tl v M ^ 2 = ‖v‖ ^ 2 - ∑ n ∈ Finset.range M, ⟪G.b n, v⟫ ^ 2 :=
  Real.sq_sqrt (sub_nonneg.2 (G.part_le v _))

lemma tl_nonneg (v : H) (M : ℕ) : 0 ≤ G.tl v M := Real.sqrt_nonneg _

lemma tl_le (v : H) (M : ℕ) : G.tl v M ≤ ‖v‖ := by
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  have : 0 ≤ ∑ n ∈ Finset.range M, ⟪G.b n, v⟫ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma tl_lim (v : H) : Tendsto (G.tl v) atTop (𝓝 0) := by
  have h1 : Tendsto (fun M => ‖v‖ ^ 2 - ∑ n ∈ Finset.range M, ⟪G.b n, v⟫ ^ 2) atTop (𝓝 (‖v‖ ^ 2 - ‖v‖ ^ 2)) :=
    tendsto_const_nhds.sub (G.par v).tendsto_sum_nat
  have h2 := (Real.continuous_sqrt.tendsto _).comp h1
  rw [sub_self, Real.sqrt_zero] at h2
  exact h2

lemma Ico_le (v : H) (M N : ℕ) : ∑ n ∈ Finset.Ico M N, ⟪G.b n, v⟫ ^ 2 ≤ G.tl v M ^ 2 := by
  rw [tl_sq, le_sub_iff_add_le]
  rcases le_or_gt M N with h | h
  · rw [add_comm, Finset.sum_range_add_sum_Ico _ h]; exact G.part_le v _
  · rw [Finset.Ico_eq_empty_of_le h.le, Finset.sum_empty, zero_add]; exact G.part_le v _

/-- `∫ |∂₀∂₁∂₂ ∂^l f|`。 -/
noncomputable def _root_.ConformalPhi4.Flow.FC.Nl (l : List (Fin 3)) (f : Sm) : ℝ≥0∞ := ∫⁻ x, ‖(pw (d3 ++ l) f : E3 → ℝ) x‖ₑ

lemma _root_.ConformalPhi4.Flow.FC.Nl_add (l : List (Fin 3)) (f g : Sm) : Nl l (f + g) ≤ Nl l f + Nl l g := by
  unfold Nl
  rw [← lintegral_add_left ((sm_cont _).measurable.enorm)]
  refine lintegral_mono fun x => ?_
  rw [map_add]; exact enorm_add_le _ _

lemma _root_.ConformalPhi4.Flow.FC.Nl_smul (l : List (Fin 3)) (c : ℝ) (f : Sm) : Nl l (c • f) = ‖c‖ₑ * Nl l f := by
  unfold Nl
  rw [← lintegral_const_mul _ ((sm_cont _).measurable.enorm)]
  refine lintegral_congr fun x => ?_
  rw [map_smul]; exact enorm_smul c ((pw (d3 ++ l) f : E3 → ℝ) x)

/-- 紧支时 `sup |∂^l f| ≤ Nl l f`。 -/
lemma _root_.ConformalPhi4.Flow.FC.sup_Nl {f : Sm} (h : HasCompactSupport (f : E3 → ℝ)) (l : List (Fin 3)) (x : E3) :
    ‖(pw l f : E3 → ℝ) x‖ₑ ≤ Nl l f := by
  have := sup_int (pw_cpt h l) x
  rwa [← pw_append] at this

lemma _root_.ConformalPhi4.Flow.FC.Nl_fin {f : Sm} (h : HasCompactSupport (f : E3 → ℝ)) (l : List (Fin 3)) : Nl l f ≠ ⊤ :=
  ((sm_cont _).integrable_of_hasCompactSupport (pw_cpt h _)).2.ne

/-- 尾项的积分。 -/
noncomputable def Tl (l : List (Fin 3)) (M : ℕ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (4 * G.tl ((G.K.Dw (d3 ++ l)).k x) M)

lemma tl_meas (K : Kr H) (M : ℕ) : Continuous fun x => G.tl (K.k x) M := by
  unfold tl
  have := K.cont
  fun_prop

lemma Tl_zero_ne (l : List (Fin 3)) : ∫⁻ x, ENNReal.ofReal (4 * ‖(G.K.Dw (d3 ++ l)).k x‖) ≠ ⊤ :=
  (((G.K.Dw (d3 ++ l)).norm_int.const_mul 4).lintegral_lt_top).ne

lemma Tl_le (l : List (Fin 3)) (M : ℕ) : G.Tl l M ≤ ∫⁻ x, ENNReal.ofReal (4 * ‖(G.K.Dw (d3 ++ l)).k x‖) :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (G.tl_le _ _) (by norm_num))

lemma Tl_lim (l : List (Fin 3)) : Tendsto (G.Tl l) atTop (𝓝 0) := by
  have h1 := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure E3))
    (F := fun M x => ENNReal.ofReal (4 * G.tl ((G.K.Dw (d3 ++ l)).k x) M)) (f := fun _ => 0)
    (fun x => ENNReal.ofReal (4 * ‖(G.K.Dw (d3 ++ l)).k x‖))
    (fun M => (continuous_const.mul (G.tl_meas _ M)).measurable.ennreal_ofReal)
    (fun M => ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (G.tl_le _ _) (by norm_num)))
    (G.Tl_zero_ne l) (ae_of_all _ fun x => by
      have := ENNReal.tendsto_ofReal ((G.tl_lim ((G.K.Dw (d3 ++ l)).k x)).const_mul 4)
      simpa using this)
  rw [lintegral_zero] at h1
  exact h1

lemma ps_joint (s : Finset ℕ) (l : List (Fin 3)) : Measurable fun q : Xc × E3 => (pw l (G.ps s q.1) : E3 → ℝ) q.2 := by
  simp only [pw_ps, fin]
  refine Finset.measurable_sum _ fun n _ => ?_
  have h1 : Continuous fun x => ⟪G.b n, (G.K.Dw l).k x⟫ := continuous_const.inner (G.K.Dw l).cont
  exact ((measurable_pi_apply n).comp measurable_fst).mul (h1.measurable.comp measurable_snd)

lemma Nl_ps_meas (s : Finset ℕ) (l : List (Fin 3)) : Measurable fun ξ => Nl l (G.ps s ξ) :=
  (G.ps_joint s (d3 ++ l)).enorm.lintegral_prod_right'

/-- 部分和的范数的期望。 -/
lemma E_Nl (l : List (Fin 3)) (M N : ℕ) : ∫⁻ ξ, Nl l (G.ps (Finset.Ico M N) ξ) ∂(stdγ ℕ) ≤ G.Tl l M := by
  unfold Nl
  rw [lintegral_lintegral_swap (G.ps_joint _ _).enorm.aemeasurable]
  refine lintegral_mono fun x => ?_
  simp only [pw_ps]
  exact fin_abs _ _ (G.tl_nonneg _ _) (G.Ico_le _ _ _)

/-- 子列。 -/
lemma ex_sub : ∃ M : ℕ → ℕ, StrictMono M ∧ ∀ j, ∀ i ≤ j, ∀ l ∈ (Encodable.decode i : Option (List (Fin 3))),
    G.Tl l (M j) ≤ (2 : ℝ≥0∞)⁻¹ ^ j := by
  refine extraction_forall_of_eventually (P := fun j M => ∀ i ≤ j, ∀ l ∈ (Encodable.decode i : Option (List (Fin 3))),
    G.Tl l M ≤ (2 : ℝ≥0∞)⁻¹ ^ j) (fun j => ?_)
  have h1 : ∀ i ∈ Finset.range (j + 1), ∀ᶠ M in atTop, ∀ l ∈ (Encodable.decode i : Option (List (Fin 3))), G.Tl l M ≤ (2 : ℝ≥0∞)⁻¹ ^ j := by
    intro i _
    rcases (Encodable.decode i : Option (List (Fin 3))) with _ | l
    · exact Eventually.of_forall fun _ l hl => by simp at hl
    · have h2 : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ j := ENNReal.pow_pos (by simp) _
      filter_upwards [(G.Tl_lim l).eventually (gt_mem_nhds h2)] with M hM l' hl'
      obtain rfl : l = l' := by simpa using hl'
      exact hM.le
  have h2 := (Filter.eventually_all_finset (Finset.range (j + 1))).2 h1
  exact h2.mono fun M hM i hi => hM i (Finset.mem_range.2 (by omega))

/-- 选定的子列。 -/
noncomputable def M : ℕ → ℕ := G.ex_sub.choose

lemma M_mono : StrictMono G.M := G.ex_sub.choose_spec.1

/-- 第 `j` 段。 -/
noncomputable def seg : ℕ → Finset ℕ
  | 0 => Finset.Ico 0 (G.M 0)
  | j + 1 => Finset.Ico (G.M j) (G.M (j + 1))

lemma sum_seg {A : Type*} [AddCommMonoid A] (f : ℕ → A) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), ∑ n ∈ G.seg i, f n = ∑ n ∈ Finset.range (G.M j), f n := by
  induction j with
  | zero => simp [seg]
  | succ j ih => rw [Finset.sum_range_succ, ih, seg, Finset.sum_range_add_sum_Ico _ (G.M_mono (Nat.lt_succ_self j)).le]

/-- 收敛的集合，是线性子空间。 -/
noncomputable def Dom : Submodule ℝ Xc where
  carrier := {ξ | ∀ l, ∑' j, Nl l (G.ps (G.seg j) ξ) ≠ ⊤}
  zero_mem' l := by
    have : ∀ j, G.ps (G.seg j) 0 = 0 := fun j => by simp [ps]
    simp only [this]
    have h0 : Nl l 0 = 0 := by unfold Nl; simp
    rw [h0]; simp
  add_mem' {ξ η} h h' l := by
    have h1 : ∀ j, G.ps (G.seg j) (ξ + η) = G.ps (G.seg j) ξ + G.ps (G.seg j) η := fun j => by
      simp only [ps, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    simp only [h1]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h l, h' l⟩) ?_
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun j => Nl_add _ _ _
  smul_mem' c ξ h l := by
    have h1 : ∀ j, G.ps (G.seg j) (c • ξ) = c • G.ps (G.seg j) ξ := fun j => by
      simp only [ps, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    simp only [h1, Nl_smul]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by simp) (h l)

lemma mem_Dom {ξ : Xc} : ξ ∈ G.Dom ↔ ∀ l, ∑' j, Nl l (G.ps (G.seg j) ξ) ≠ ⊤ := Iff.rfl

lemma Dom_meas : MeasurableSet (G.Dom : Set Xc) := by
  have : (G.Dom : Set Xc) = ⋂ l, {ξ | ∑' j, Nl l (G.ps (G.seg j) ξ) ≠ ⊤} := by
    ext ξ; simp [mem_Dom]
  rw [this]
  refine MeasurableSet.iInter fun l => ?_
  exact (Measurable.tsum fun j => G.Nl_ps_meas _ _) (measurableSet_singleton ⊤).compl

/-- 几乎处处收敛。 -/
theorem ae_Dom : ∀ᵐ ξ ∂(stdγ ℕ), ξ ∈ G.Dom := by
  simp only [mem_Dom]
  rw [ae_all_iff]
  intro l
  have h1 : ∫⁻ ξ, ∑' j, Nl l (G.ps (G.seg j) ξ) ∂(stdγ ℕ) ≠ ⊤ := by
    rw [lintegral_tsum fun j => (G.Nl_ps_meas _ _).aemeasurable]
    set A : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (4 * ‖(G.K.Dw (d3 ++ l)).k x‖) with hA
    have hA1 : A ≠ ⊤ := G.Tl_zero_ne l
    have h2 : ∀ j, ∫⁻ ξ, Nl l (G.ps (G.seg j) ξ) ∂(stdγ ℕ) ≤ (if j ≤ Encodable.encode l then A else 0) + 2 * (2 : ℝ≥0∞)⁻¹ ^ j := by
      intro j
      rcases j with _ | j
      · refine (G.E_Nl l 0 _).trans ((G.Tl_le _ _).trans ?_)
        rw [if_pos (Nat.zero_le _)]; exact le_self_add
      · refine (G.E_Nl l _ _).trans ?_
        split_ifs with h
        · exact (G.Tl_le _ _).trans le_self_add
        · refine (G.ex_sub.choose_spec.2 j (Encodable.encode l) (by omega) l (by simp)).trans ?_
          rw [zero_add, pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · rw [tsum_eq_sum (s := Finset.range (Encodable.encode l + 1)) fun j hj => if_neg fun h => hj (Finset.mem_range.2 (by omega))]
      exact (ENNReal.sum_lt_top.2 fun j _ => by split_ifs; exacts [hA1.lt_top, ENNReal.zero_lt_top]).ne
    · refine ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 ?_)
      rw [ENNReal.one_sub_inv_two]; simp
  exact (ae_lt_top (Measurable.tsum fun j => G.Nl_ps_meas _ _) h1).mono fun ξ h => h.ne

lemma ex_lim {ξ : Xc} (h : ξ ∈ G.Dom) : ∃ F : Sm, ∀ l x, HasSum (fun j => (pw l (G.ps (G.seg j) ξ) : E3 → ℝ) x) ((pw l F : E3 → ℝ) x) :=
  sum_sm (v := fun l j => (Nl l (G.ps (G.seg j) ξ)).toReal) (fun l => ENNReal.summable_toReal (h l)) fun l j x => by
    have h1 := sup_Nl (G.ps_cpt (G.seg j) ξ) l x
    rw [Real.enorm_eq_ofReal_abs] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal (Nl_fin (G.ps_cpt _ _) l)).1 h1

open Classical in
/-- **高斯场。** -/
noncomputable def I (ξ : Xc) : Sm := if h : ξ ∈ G.Dom then (G.ex_lim h).choose else 0

lemma I_sum {ξ : Xc} (h : ξ ∈ G.Dom) (l : List (Fin 3)) (x : E3) :
    HasSum (fun j => (pw l (G.ps (G.seg j) ξ) : E3 → ℝ) x) ((pw l (G.I ξ) : E3 → ℝ) x) := by
  rw [I, dif_pos h]; exact (G.ex_lim h).choose_spec l x

/-- 子列上的部分和。 -/
lemma I_lim {ξ : Xc} (h : ξ ∈ G.Dom) (l : List (Fin 3)) (x : E3) :
    Tendsto (fun j => fin (Finset.range (G.M j)) (fun n => ⟪G.b n, (G.K.Dw l).k x⟫) ξ) atTop (𝓝 ((pw l (G.I ξ) : E3 → ℝ) x)) := by
  have h1 := ((tendsto_add_atTop_iff_nat 1).2 (G.I_sum h l x).tendsto_sum_nat)
  refine h1.congr fun j => ?_
  simp only [pw_ps, fin]
  exact G.sum_seg _ j

lemma I_ext {ξ : Xc} (h : ξ ∈ G.Dom) {F : Sm} (hF : ∀ x, Tendsto (fun j => fin (Finset.range (G.M j)) (fun n => ⟪G.b n, G.K.k x⟫) ξ)
    atTop (𝓝 ((F : E3 → ℝ) x))) : G.I ξ = F := by
  ext x; exact tendsto_nhds_unique (G.I_lim h [] x) (hF x)

lemma I_add {ξ η : Xc} (h : ξ ∈ G.Dom) (h' : η ∈ G.Dom) : G.I (ξ + η) = G.I ξ + G.I η :=
  G.I_ext (G.Dom.add_mem h h') fun x => ((G.I_lim h [] x).add (G.I_lim h' [] x)).congr fun j => by
    simp only [fin, Pi.add_apply, add_mul, Finset.sum_add_distrib]; rfl

lemma I_smul (c : ℝ) {ξ : Xc} (h : ξ ∈ G.Dom) : G.I (c • ξ) = c • G.I ξ :=
  G.I_ext (G.Dom.smul_mem c h) fun x => ((G.I_lim h [] x).const_mul c).congr fun j => by
    simp only [fin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]; rfl

/-- 各段的尾项。 -/
noncomputable def Ts (l : List (Fin 3)) : ℕ → ℝ≥0∞
  | 0 => G.Tl l 0
  | j + 1 => G.Tl l (G.M j)

lemma Ts_sum (l : List (Fin 3)) : ∑' j, G.Ts l j ≠ ⊤ := by
  set A : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (4 * ‖(G.K.Dw (d3 ++ l)).k x‖) with hA
  have hA1 : A ≠ ⊤ := G.Tl_zero_ne l
  have h2 : ∀ j, G.Ts l j ≤ (if j ≤ Encodable.encode l then A else 0) + 2 * (2 : ℝ≥0∞)⁻¹ ^ j := by
    intro j
    rcases j with _ | j
    · refine (G.Tl_le _ _).trans ?_
      rw [if_pos (Nat.zero_le _)]; exact le_self_add
    · show G.Tl l (G.M j) ≤ _
      split_ifs with h
      · exact (G.Tl_le _ _).trans le_self_add
      · refine (G.ex_sub.choose_spec.2 j (Encodable.encode l) (by omega) l (by simp)).trans ?_
        rw [zero_add, pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · rw [tsum_eq_sum (s := Finset.range (Encodable.encode l + 1)) fun j hj => if_neg fun h => hj (Finset.mem_range.2 (by omega))]
    exact (ENNReal.sum_lt_top.2 fun j _ => by split_ifs; exacts [hA1.lt_top, ENNReal.zero_lt_top]).ne
  · refine ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 ?_)
    rw [ENNReal.one_sub_inv_two]; simp

/-- 平移的方向：`v ∈ H` 的坐标。 -/
noncomputable def co (v : H) : LS := ⟨fun n => ⟪G.b n, v⟫, (G.par v).summable⟩

lemma co_norm (v : H) : ‖G.co v‖ = ‖v‖ := by
  have h : ‖G.co v‖ ^ 2 = ‖v‖ ^ 2 := by rw [LS.norm_sq]; exact (G.par v).tsum_eq
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1 h

/-- 极化：`Σ ⟨b_n, v⟩⟨b_n, w⟩ = ⟨v, w⟩`。 -/
lemma par2 (v w : H) : HasSum (fun n => ⟪G.b n, v⟫ * ⟪G.b n, w⟫) ⟪v, w⟫ := by
  have h := (((G.par (v + w)).sub (G.par v)).sub (G.par w)).div_const 2
  have e : (‖v + w‖ ^ 2 - ‖v‖ ^ 2 - ‖w‖ ^ 2) / 2 = ⟪v, w⟫ := by rw [@norm_add_sq_real]; ring
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [inner_add_right]; ring

lemma LS_bd (v : H) (l : List (Fin 3)) (M N : ℕ) : Nl l (G.ps (Finset.Ico M N) (G.co v).c) ≤ ENNReal.ofReal ‖v‖ * G.Tl l M := by
  unfold Nl Tl
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [pw_ps, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set w := (G.K.Dw (d3 ++ l)).k x with hw
  have h1 : |fin (Finset.Ico M N) (fun n => ⟪G.b n, w⟫) (G.co v).c| ≤ ‖v‖ * G.tl w M := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (G.tl_nonneg _ _))
    rw [mul_pow]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    exact mul_le_mul (G.part_le v _) (G.Ico_le _ _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  refine h1.trans ?_
  nlinarith [mul_nonneg (norm_nonneg v) (G.tl_nonneg w M)]

lemma co_mem (v : H) : (G.co v).c ∈ G.Dom := by
  intro l
  have h1 : ∀ j, Nl l (G.ps (G.seg j) (G.co v).c) ≤ ENNReal.ofReal ‖v‖ * G.Ts l j := by
    intro j
    rcases j with _ | j
    · exact G.LS_bd v l 0 _
    · exact G.LS_bd v l (G.M j) _
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (G.Ts_sum l)

/-- **平移的方向上的场。** -/
lemma I_co (v : H) : G.I (G.co v).c = G.K.tst v := by
  refine G.I_ext (G.co_mem v) fun x => ?_
  exact (G.par2 v (G.K.k x)).tendsto_sum_nat.comp G.M_mono.tendsto_atTop

/-- 支集。 -/
lemma I_supp {ξ : Xc} {x : E3} (h : G.K.k x = 0) : (G.I ξ : E3 → ℝ) x = 0 := by
  by_cases hξ : ξ ∈ G.Dom
  · refine tendsto_nhds_unique (G.I_lim hξ [] x) (tendsto_const_nhds.congr fun j => ?_)
    exact (Finset.sum_eq_zero fun n _ => by
      show ξ n * ⟪G.b n, (G.K.Dw []).k x⟫ = 0
      rw [show (G.K.Dw []).k x = 0 from h, inner_zero_right, mul_zero]).symm
  · rw [I, dif_neg hξ]; rfl

lemma I_cpt (ξ : Xc) : HasCompactSupport (G.I ξ : E3 → ℝ) :=
  G.K.cpt.mono fun _ hx => fun h0 => hx (G.I_supp h0)

/-- 可测。 -/
lemma I_meas : Measurable G.I := by
  classical
  refine meas_iff.2 fun y => ?_
  refine measurable_of_tendsto_metrizable (f := fun j ξ => if ξ ∈ G.Dom then
    fin (Finset.range (G.M j)) (fun n => ⟪G.b n, G.K.k y⟫) ξ else 0) (fun j => Measurable.ite G.Dom_meas (fin_meas _ _) measurable_const)
    (tendsto_pi_nhds.2 fun ξ => ?_)
  by_cases h : ξ ∈ G.Dom
  · simp only [if_pos h]; exact G.I_lim h [] y
  · simp only [if_neg h]; rw [I, dif_neg h]; exact tendsto_const_nhds

lemma I_neg (ξ : Xc) : G.I (-ξ) = -G.I ξ := by
  by_cases h : ξ ∈ G.Dom
  · have := G.I_smul (-1) h
    rw [neg_one_smul] at this
    exact this.trans (neg_one_smul ℝ (G.I ξ))
  · have h' : -ξ ∉ G.Dom := fun h1 => h (by simpa using G.Dom.neg_mem h1)
    rw [I, dif_neg h', I, dif_neg h, neg_zero]

/-- **指数矩。** -/
theorem I_exp (l : List (Fin 3)) (x : E3) {lam : ℝ} (h0 : 0 ≤ lam) (h : lam * ‖(G.K.Dw l).k x‖ ^ 2 ≤ 1 / 4) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (lam * (pw l (G.I ξ) : E3 → ℝ) x ^ 2)) ∂(stdγ ℕ) ≤ 2 := by
  set f : ℕ → Xc → ℝ≥0∞ := fun j ξ => ENNReal.ofReal (Real.exp (lam *
    fin (Finset.range (G.M j)) (fun n => ⟪G.b n, (G.K.Dw l).k x⟫) ξ ^ 2)) with hf
  have hm : ∀ j, Measurable (f j) := fun j => by
    have := fin_meas (Finset.range (G.M j)) (fun n => ⟪G.b n, (G.K.Dw l).k x⟫)
    simp only [hf]; fun_prop
  have h1 : ∀ᵐ ξ ∂(stdγ ℕ), ENNReal.ofReal (Real.exp (lam * (pw l (G.I ξ) : E3 → ℝ) x ^ 2)) = liminf (fun j => f j ξ) atTop := by
    filter_upwards [G.ae_Dom] with ξ hξ
    refine (Tendsto.liminf_eq ?_).symm
    have hc : Continuous fun u : ℝ => ENNReal.ofReal (Real.exp (lam * u ^ 2)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact (hc.tendsto _).comp (G.I_lim hξ l x)
  rw [lintegral_congr_ae h1]
  refine (lintegral_liminf_le hm).trans ?_
  refine (liminf_le_liminf (v := fun _ => 2) (Eventually.of_forall fun j => ?_)).trans (by rw [liminf_const])
  refine fin_sq _ _ h0 ((mul_le_mul_of_nonneg_left (G.part_le _ _) h0).trans h)

end GF

end FC

end Flow

end ConformalPhi4
