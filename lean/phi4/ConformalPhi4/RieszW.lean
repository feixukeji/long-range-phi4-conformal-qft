/-
最粗的场所需的核：`𝒩_T = T^{-3} 𝒩(·/T)`，

  `∫ (∂^α 𝒩_T)(x₀ - x) C(y - x) dx = ∫_T^∞ (∂^α Q_τ)(x₀ - y) dτ`，`Q_τ = S_τ * S_τ`，`C = ∫_0^∞ Q_τ dτ`。

也就是给定 `φ` 时 `∂^α B(x₀)` 的条件期望是 `∫ (∂^α 𝒩_T)(x₀ - x) φ(x) dx`。
-/
import ConformalPhi4.RieszU

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal Convolution RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

lemma cvl_cpt {f h : Sm} (hf : Cs f) (hh : Cs h) : Cs (cvl f h) := by
  have : (cvl f h : E3 → ℝ) = (f : E3 → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (h : E3 → ℝ) := by rw [cvl, dif_pos hf]
  unfold Cs; rw [this]; exact hf.convolution _ hh

lemma cvl_comm {f h : Sm} (hf : Cs f) (hh : Cs h) : cvl f h = cvl h f := by
  ext x
  rw [cvl_apply hf, cvl_apply' hh]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

lemma sm_i {f : Sm} (hf : Cs f) : Integrable (f : E3 → ℝ) volume := (sm_cont f).integrable_of_hasCompactSupport hf

lemma cvl_assoc {f h k : Sm} (hf : Cs f) (hh : Cs h) : cvl (cvl f h) k = cvl f (cvl h k) := by
  ext x
  rw [cvl_apply (cvl_cpt hf hh), cvl_apply hf]
  simp only [cvl_apply hf, cvl_apply hh]
  -- 变量 (z, w) ↦ f(w) h(z-w) k(x-z)
  have hc : Continuous fun q : E3 × E3 => (f : E3 → ℝ) q.2 * (h : E3 → ℝ) (q.1 - q.2) * (k : E3 → ℝ) (x - q.1) :=
    (((sm_cont f).comp continuous_snd).mul ((sm_cont h).comp (continuous_fst.sub continuous_snd))).mul ((sm_cont k).comp (continuous_const.sub continuous_fst))
  have hs : HasCompactSupport fun q : E3 × E3 => (f : E3 → ℝ) q.2 * (h : E3 → ℝ) (q.1 - q.2) * (k : E3 → ℝ) (x - q.1) := by
    refine HasCompactSupport.intro ((hf.isCompact.add hh.isCompact).prod hf.isCompact) fun q hq => ?_
    by_contra hne
    have h1 : (f : E3 → ℝ) q.2 ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have h2 : (h : E3 → ℝ) (q.1 - q.2) ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    exact hq ⟨⟨q.2, subset_tsupport _ h1, q.1 - q.2, subset_tsupport _ h2, by simp⟩, subset_tsupport _ h1⟩
  have hI := hc.integrable_of_hasCompactSupport (μ := (volume : Measure E3).prod volume) hs
  have e1 : ∫ z, (∫ w, (f : E3 → ℝ) w * (h : E3 → ℝ) (z - w)) * (k : E3 → ℝ) (x - z) = ∫ z, ∫ w, (f : E3 → ℝ) w * (h : E3 → ℝ) (z - w) * (k : E3 → ℝ) (x - z) :=
    integral_congr_ae (ae_of_all _ fun z => (integral_mul_const _ _).symm)
  rw [e1, integral_integral_swap (f := fun z w => (f : E3 → ℝ) w * (h : E3 → ℝ) (z - w) * (k : E3 → ℝ) (x - z)) hI]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show ∫ z, (f : E3 → ℝ) w * (h : E3 → ℝ) (z - w) * (k : E3 → ℝ) (x - z) = (f : E3 → ℝ) w * ∫ z, (h : E3 → ℝ) z * (k : E3 → ℝ) (x - w - z)
  rw [← integral_const_mul, ← integral_add_right_eq_self (μ := (volume : Measure E3)) (fun z => (f : E3 → ℝ) w * (h : E3 → ℝ) (z - w) * (k : E3 → ℝ) (x - z)) w]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show (f : E3 → ℝ) w * (h : E3 → ℝ) (z + w - w) * (k : E3 → ℝ) (x - (z + w)) = _
  rw [add_sub_cancel_right, show x - (z + w) = x - w - z by abel, mul_assoc]

lemma cvl_smul_left {f h : Sm} (hf : Cs f) (c : ℝ) : cvl (c • f) h = c • cvl f h := by
  have hc : Cs (c • f) := by
    have : ((c • f : Sm) : E3 → ℝ) = fun x => c * (f : E3 → ℝ) x := rfl
    unfold Cs; rw [this]; exact hf.mul_left
  ext x
  rw [cvl_apply hc]
  show _ = c * (cvl f h : E3 → ℝ) x
  rw [cvl_apply hf, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by show c * (f : E3 → ℝ) z * _ = _; ring)

lemma cvl_smul_right {f h : Sm} (hf : Cs f) (c : ℝ) : cvl f (c • h) = c • cvl f h := by
  ext x
  rw [cvl_apply hf]
  show _ = c * (cvl f h : E3 → ℝ) x
  rw [cvl_apply hf, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by show (f : E3 → ℝ) z * (c * (h : E3 → ℝ) (x - z)) = _; ring)

lemma cvl_even {f h : Sm} (hf : Cs f) (h1 : ∀ x : E3, (f : E3 → ℝ) (-x) = (f : E3 → ℝ) x) (h2 : ∀ x : E3, (h : E3 → ℝ) (-x) = (h : E3 → ℝ) x) (x : E3) :
    (cvl f h : E3 → ℝ) (-x) = (cvl f h : E3 → ℝ) x := by
  rw [cvl_apply hf, cvl_apply hf, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show (f : E3 → ℝ) (-z) * (h : E3 → ℝ) (-x - -z) = _
  rw [h1, show -x - -z = -(x - z) by abel, h2]

lemma smul_cs {f : Sm} (hf : Cs f) (c : ℝ) : Cs (c • f) := by
  have : ((c • f : Sm) : E3 → ℝ) = fun x => c * (f : E3 → ℝ) x := rfl
  unfold Cs; rw [this]; exact hf.mul_left

namespace CD

variable (D : CD)

/-- `u = 𝗀 * 𝗀`。 -/
noncomputable def ug : Sm := cvl D.g D.g

lemma ug_cs : Cs D.ug := cvl_cpt D.gc D.gc

lemma ug_nonneg (x : E3) : 0 ≤ (D.ug : E3 → ℝ) x := by
  rw [ug, cvl_apply D.gc]; exact integral_nonneg fun z => mul_nonneg (D.g0 _) (D.g0 _)

lemma ug_zero : 0 < (D.ug : E3 → ℝ) 0 := by
  rw [ug, cvl_apply D.gc]
  have e : ∀ z : E3, (D.g : E3 → ℝ) z * (D.g : E3 → ℝ) (0 - z) = (D.g : E3 → ℝ) z ^ 2 := fun z => by rw [zero_sub, D.ge, sq]
  simp only [e]
  obtain ⟨x, hx⟩ : ∃ x : E3, (D.g : E3 → ℝ) x ≠ 0 := by
    by_contra h; push Not at h
    have := D.g1; simp only [h, integral_zero, lt_irrefl] at this
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero ((sm_cont D.g).pow 2) ?_ (fun z => sq_nonneg _) (x := x) (pow_ne_zero 2 hx)
  have := HasCompactSupport.mul_right (f := (D.g : E3 → ℝ)) (f' := (D.g : E3 → ℝ)) D.gc
  have e2 : (fun z : E3 => (D.g : E3 → ℝ) z ^ 2) = (D.g : E3 → ℝ) * (D.g : E3 → ℝ) := funext fun z => sq _
  show HasCompactSupport fun z : E3 => (D.g : E3 → ℝ) z ^ 2
  rw [e2]; exact this

/-- `W = ρ * ρ`。 -/
noncomputable def Wρ : Sm := cvl D.ρ D.ρ
lemma Wρ_cs : Cs D.Wρ := cvl_cpt D.ρc D.ρc
lemma Wρ_even (x : E3) : (D.Wρ : E3 → ℝ) (-x) = (D.Wρ : E3 → ℝ) x := cvl_even D.ρc D.ρe D.ρe x

/-- `P_τ(x) = τ^{-2Δ-1} u(x/τ)`。 -/
noncomputable def Pt (τ : ℝ) : Sm := scl (τ ^ (-(2 * D.Δ + 1))) τ⁻¹ D.ug

lemma pw_Pt (l : List (Fin 3)) {τ : ℝ} (hτ : 0 < τ) (x : E3) : (pw l (D.Pt τ) : E3 → ℝ) x = τ ^ (-(2 * D.Δ + 1 + l.length)) * (pw l D.ug : E3 → ℝ) (τ⁻¹ • x) := by
  rw [Pt, pw_scl, scl_apply]
  congr 1
  rw [show -(2 * D.Δ + 1 + (l.length : ℝ)) = -(2 * D.Δ + 1) + -(l.length : ℝ) by ring, Real.rpow_add hτ, Real.rpow_neg hτ.le (l.length : ℝ), Real.rpow_natCast, inv_pow]

lemma Pt_eq {τ : ℝ} (hτ : 0 < τ) : D.Pt τ = τ ^ (-(2 * D.Δ + 4)) • cvl (D.gt τ) (D.gt τ) := by
  ext x
  show τ ^ (-(2 * D.Δ + 1)) * (D.ug : E3 → ℝ) (τ⁻¹ • x) = τ ^ (-(2 * D.Δ + 4)) * (cvl (D.gt τ) (D.gt τ) : E3 → ℝ) x
  rw [cvl_apply (D.gt_cpt hτ), ug, cvl_apply D.gc]
  have h1 := Measure.integral_comp_smul (volume : Measure E3) (fun z => (D.g : E3 → ℝ) z * (D.g : E3 → ℝ) (τ⁻¹ • x - z)) τ⁻¹
  rw [fr3, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul] at h1
  have h2 : ∫ z, (D.gt τ : E3 → ℝ) z * (D.gt τ : E3 → ℝ) (x - z) = ∫ z, (D.g : E3 → ℝ) (τ⁻¹ • z) * (D.g : E3 → ℝ) (τ⁻¹ • x - τ⁻¹ • z) :=
    integral_congr_ae (ae_of_all _ fun z => by simp [gt, smul_sub])
  rw [h2, h1, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast τ 3, ← Real.rpow_add hτ]; congr 1; push_cast; ring

/-- `Q_τ = S_τ * S_τ`。 -/
noncomputable def Qt (τ : ℝ) : Sm := cvl (D.S τ) (D.S τ)

lemma Qt_eq {τ : ℝ} (hτ : 0 < τ) : D.Qt τ = cvl D.Wρ (D.Pt τ) := by
  have hg := D.gt_cpt hτ
  have h1 : cvl (cvl D.ρ (D.gt τ)) (cvl D.ρ (D.gt τ)) = cvl D.Wρ (cvl (D.gt τ) (D.gt τ)) := by
    rw [cvl_assoc D.ρc hg, ← cvl_assoc hg D.ρc, cvl_comm hg D.ρc, cvl_assoc D.ρc hg, ← cvl_assoc D.ρc D.ρc]; rfl
  rw [Qt, S, cvl_smul_left (cvl_cpt D.ρc hg), cvl_smul_right (cvl_cpt D.ρc hg), h1, D.Pt_eq hτ, cvl_smul_right D.Wρ_cs, smul_smul, ← Real.rpow_add hτ]
  congr 2; ring

section ker

variable (hrad : Rad (D.g : E3 → ℝ))

include hrad in
lemma ug_rad : Rad (D.ug : E3 → ℝ) := fun x x' hx => by
  obtain ⟨R, h1, h2, h4, h5⟩ := ex_rot hx
  rw [ug, cvl_apply D.gc, cvl_apply D.gc, ← h1.integral_comp' (fun z => (D.g : E3 → ℝ) z * (D.g : E3 → ℝ) (x' - z))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e1 : eu (R z) = eu z := by have := h2 z 0; rwa [h4, sub_zero, sub_zero] at this
  show (D.g : E3 → ℝ) z * (D.g : E3 → ℝ) (x - z) = (D.g : E3 → ℝ) (R z) * (D.g : E3 → ℝ) (x' - R z)
  rw [hrad (R z) z e1, hrad (x - z) (x' - R z) (by rw [← h5, h2])]

lemma a1 : 1 < 4 - 2 * D.Δ := by have := D.hΔ'; linarith
lemma a3 : 4 - 2 * D.Δ < 3 := by have := D.hΔ; linarith
lemma b1 : 1 < 2 * D.Δ := by have := D.hΔ; linarith
lemma b3 : 2 * D.Δ < 3 := by have := D.hΔ'; linarith

lemma kdec : Dec (4 - 2 * D.Δ) (Kc (4 - 2 * D.Δ) D.ug) := Kc_dec D.ug_cs (by linarith [D.a1]) D.a3

/-- 归一化常数。 -/
noncomputable def cR : ℝ := UU (2 * D.Δ) D.ug e1 * (cF (4 - 2 * D.Δ) (2 * D.Δ) * cN)

lemma cR_pos : 0 < D.cR := mul_pos (UU_pos (by linarith [D.b1]) D.ug_cs D.ug_nonneg D.ug_zero)
  (mul_pos (cF_pos D.a1 D.a3 D.b1 D.b3 (by ring)) cN_pos)

/-- `𝒩`。 -/
noncomputable def NN : Sm := (-(D.cR)⁻¹) • lap (HH D.a1 D.kdec)

/-- `𝒩_T = T^{-3} 𝒩(·/T)`。 -/
noncomputable def NT (T : ℝ) : Sm := scl (T⁻¹ ^ 3) T⁻¹ D.NN

lemma pw_NT (l : List (Fin 3)) (T : ℝ) (x : E3) : (pw l (D.NT T) : E3 → ℝ) x = T⁻¹ ^ (3 + l.length) * (pw l D.NN : E3 → ℝ) (T⁻¹ • x) := by
  rw [NT, pw_scl, scl_apply, pow_add]

include hrad in
/-- **核的衰减。** -/
theorem NN_dec : Dec (6 - 2 * D.Δ) D.NN := fun l => by
  have h1 := A_dec D.a1 D.a3 D.kdec (Kc_rad D.ug_cs (by linarith [D.a1]) D.a3 (D.ug_rad hrad)) l
  obtain ⟨C, hC, h2⟩ := h1
  refine ⟨(D.cR)⁻¹ * C, mul_nonneg (inv_nonneg.2 D.cR_pos.le) hC, fun x => ?_⟩
  rw [NN, map_smul]
  show |(-(D.cR)⁻¹) * (pw l (lap (HH D.a1 D.kdec)) : E3 → ℝ) x| ≤ _
  rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 D.cR_pos), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((h2 x).trans (le_of_eq ?_)) (inv_nonneg.2 D.cR_pos.le)
  congr 2; ring

include hrad in
/-- `𝒩_T` 的导数的界。 -/
theorem NT_bd (l : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ x : E3,
    |(pw l (D.NT T) : E3 → ℝ) x| ≤ C * T⁻¹ ^ (3 + l.length) * (1 + T⁻¹ * ‖x‖) ^ (-(6 - 2 * D.Δ)) := by
  obtain ⟨C, hC, h2⟩ := D.NN_dec hrad l
  refine ⟨C, hC, fun T hT x => ?_⟩
  rw [pw_NT, abs_mul, abs_of_pos (by positivity)]
  have h3 := h2 (T⁻¹ • x)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h3
  have h4 : (1 + T⁻¹ * ‖x‖) ^ (-(6 - 2 * D.Δ + l.length)) ≤ (1 + T⁻¹ * ‖x‖) ^ (-(6 - 2 * D.Δ)) :=
    Real.rpow_le_rpow_of_exponent_le (by have : 0 ≤ T⁻¹ * ‖x‖ := by positivity
                                         linarith) (by have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
                                                       linarith)
  calc _ ≤ T⁻¹ ^ (3 + l.length) * (C * (1 + T⁻¹ * ‖x‖) ^ (-(6 - 2 * D.Δ))) := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hC)) (by positivity)
    _ = _ := by ring

/-- `𝒰(x) = ∫_0^∞ P_τ(x) dτ`。 -/
noncomputable abbrev U0 (x : E3) : ℝ := UU (2 * D.Δ) D.ug x

lemma U0_nonneg (x : E3) : 0 ≤ D.U0 x := setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 0 < τ) => mul_nonneg (by positivity) (D.ug_nonneg _)

include hrad in
/-- `𝒰 * ∂^α 𝒩_T = ∫_T^∞ ∂^α P_σ dσ`。 -/
theorem U0_NT (α : List (Fin 3)) {T : ℝ} (hT : 0 < T) (y : E3) :
    ∫ z, D.U0 (y - z) * (pw α (D.NT T) : E3 → ℝ) z = ∫ σ in Ioi T, (pw α (D.Pt σ) : E3 → ℝ) y := by
  have hae : ∀ y : E3, ∀ᵐ z : E3, z ≠ y := fun y => by simp [ae_iff, measure_singleton]
  -- `T = 1`
  have h1 : ∀ y : E3, ∫ z, D.U0 (y - z) * (pw α D.NN : E3 → ℝ) z = ∫ τ in Ioi (1 : ℝ), τ ^ (-(2 * D.Δ + 1 + α.length)) * (pw α D.ug : E3 → ℝ) (τ⁻¹ • y) := by
    intro y
    have h2 := HH_inv D.a1 D.a3 D.b1 D.b3 (by ring) D.ug_cs D.kdec α y
    have h3 : ∫ z, D.U0 (y - z) * (pw α D.NN : E3 → ℝ) z = ∫ z, (-(UU (2 * D.Δ) D.ug e1 * (D.cR)⁻¹)) * (eu (y - z) ^ (-(2 * D.Δ)) * (pw α (lap (HH D.a1 D.kdec)) : E3 → ℝ) z) := by
      refine integral_congr_ae ?_
      filter_upwards [hae y] with z hz
      rw [U0, UU_eq (D.ug_rad hrad) (sub_ne_zero.2 (Ne.symm hz)), NN, map_smul]
      show _ * (-(D.cR)⁻¹ * _) = _; ring
    have hc := D.cR_pos.ne'
    have hu := (UU_pos (by linarith [D.b1] : 0 < 2 * D.Δ) D.ug_cs D.ug_nonneg D.ug_zero).ne'
    have hf := (cF_pos D.a1 D.a3 D.b1 D.b3 (by ring)).ne'
    have hn := cN_pos.ne'
    rw [h3, integral_const_mul, h2, cR]
    field_simp
  -- 缩放
  have h4 := Measure.integral_comp_smul (volume : Measure E3) (fun z => D.U0 (y - z) * (pw α (D.NT T) : E3 → ℝ) z) T
  rw [fr3, abs_of_pos (by positivity), smul_eq_mul] at h4
  have h5 : ∫ z, D.U0 (y - z) * (pw α (D.NT T) : E3 → ℝ) z = T ^ 3 * ∫ z, D.U0 (y - T • z) * (pw α (D.NT T) : E3 → ℝ) (T • z) := by
    rw [h4, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have h6 : ∀ᵐ z : E3, D.U0 (y - T • z) * (pw α (D.NT T) : E3 → ℝ) (T • z) = T ^ (-(2 * D.Δ)) * T⁻¹ ^ (3 + α.length) * (D.U0 (T⁻¹ • y - z) * (pw α D.NN : E3 → ℝ) z) := by
    filter_upwards [hae (T⁻¹ • y)] with z hz
    have e1 : y - T • z = T • (T⁻¹ • y - z) := by rw [smul_sub, smul_inv_smul₀ hT.ne']
    have hne : T⁻¹ • y - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    rw [pw_NT, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, e1, U0, U0, UU_eq (D.ug_rad hrad) (smul_ne_zero hT.ne' hne), UU_eq (D.ug_rad hrad) hne, eu_smul hT.le,
      Real.mul_rpow hT.le (eu_nonneg _)]
    ring
  rw [h5, integral_congr_ae h6, integral_const_mul, h1]
  have h7 := integral_comp_mul_left_Ioi (fun σ : ℝ => (pw α (D.Pt σ) : E3 → ℝ) y) 1 hT
  rw [mul_one, smul_eq_mul] at h7
  have h8 : ∫ σ in Ioi T, (pw α (D.Pt σ) : E3 → ℝ) y = T * ∫ τ in Ioi (1 : ℝ), (pw α (D.Pt (T * τ)) : E3 → ℝ) y := by
    rw [h7, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  rw [h8, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 1 < τ) => ?_
  have hτ0 : 0 < τ := by linarith
  show _ = T * (pw α (D.Pt (T * τ)) : E3 → ℝ) y
  rw [D.pw_Pt α (by positivity), Real.mul_rpow hT.le hτ0.le, mul_inv, smul_smul, mul_comm T⁻¹ τ⁻¹]
  have e2 : T ^ 3 * (T ^ (-(2 * D.Δ)) * T⁻¹ ^ (3 + α.length)) = T * T ^ (-(2 * D.Δ + 1 + (α.length : ℝ))) := by
    have k1 : T⁻¹ ^ (3 + α.length) = T ^ (-((3 : ℝ) + α.length)) := by rw [Real.rpow_neg hT.le, inv_pow, ← Real.rpow_natCast]; push_cast; rfl
    have k2 : T ^ 3 = T ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    rw [k1, k2]
    nth_rewrite 4 [← Real.rpow_one T]
    rw [← Real.rpow_add hT, ← Real.rpow_add hT, ← Real.rpow_add hT]; congr 1; ring
  show T ^ 3 * (T ^ (-(2 * D.Δ)) * T⁻¹ ^ (3 + α.length) * (τ ^ (-(2 * D.Δ + 1 + (α.length : ℝ))) * (pw α D.ug : E3 → ℝ) ((τ⁻¹ * T⁻¹) • y))) = _
  rw [← mul_assoc, e2]; ring

end ker

end CD

end FC

end Flow

end ConformalPhi4
