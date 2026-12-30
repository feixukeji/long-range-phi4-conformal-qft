/-
各尺度的叠加：`H(x) = ∫_1^∞ τ^{-2} k(x/τ) dτ`，`k = |·|^{-a} * u`，`A = -c⁻¹ Δ H`。

* `sup_apply`：对参数的积分是光滑函数，导数逐项求。
* `T_zero`：`∫_0^∞ τ^{-4-|l|} (∂^l Δ k)(x/τ) dτ = 0`（几乎处处）。
* `A_dec`：`|∂^l Δ H (x)| ≤ C (1+‖x‖)^{-(a+2+|l|)}`。
-/
import ConformalPhi4.RieszN
import ConformalPhi4.CompKer

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal Convolution RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

section sup

variable {P : Type*} [MeasurableSpace P] {ν : Measure P} {S : P → Sm} {g : List (Fin 3) → P → ℝ} (h : Dm ν S g)

/-- `x ↦ ∫ v(p) (∂^l S_p)(x) dp`。 -/
noncomputable def Dm.sup (v : Lp ℝ 2 ν) (l : List (Fin 3)) : Sm := ⟨fun x => ⟪v, h.L l x⟫,
  contDiff_const.inner ℝ (contDiff_infty.2 fun n => h.contDiff_n n l)⟩

lemma Dm.pd_sup (v : Lp ℝ 2 ν) (l : List (Fin 3)) (i : Fin 3) : pd i (h.sup v l) = h.sup v (i :: l) := by
  ext x
  have h1 : HasFDerivAt (h.sup v l : E3 → ℝ) ((innerSL ℝ v).comp (h.L' l x)) x := (innerSL ℝ v).hasFDerivAt.comp x (h.diff l x)
  rw [pd_apply, h1.fderiv]
  show ⟪v, h.L' l x (Pi.single i 1)⟫ = ⟪v, h.L (i :: l) x⟫
  rw [Dm.L'_apply]
  simp [Pi.single_apply]

lemma Dm.pw_sup (v : Lp ℝ 2 ν) (l : List (Fin 3)) : pw l (h.sup v []) = h.sup v l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [pw_cons, ih, h.pd_sup]

lemma Dm.sup_apply {v : P → ℝ} (hv : MemLp v 2 ν) (l : List (Fin 3)) (x : E3) : (h.sup hv.toLp l : E3 → ℝ) x = ∫ p, v p * (pw l (S p) : E3 → ℝ) x ∂ν := by
  show ⟪hv.toLp, h.L l x⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp, h.L_ae l x] with p h1 h2
  rw [h1, h2]; simp [mul_comm]

end sup

/-- 衰减：`|∂^l f| ≤ C_l (1+‖x‖)^{-(a+|l|)}`。 -/
def Dec (a : ℝ) (f : Sm) : Prop := ∀ l : List (Fin 3), ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E3, |(pw l f : E3 → ℝ) x| ≤ C * (1 + ‖x‖) ^ (-(a + l.length))

section one

variable {a : ℝ} (ha : 1 < a) {k : Sm} (hk : Dec a k)

/-- 一族缩放。 -/
noncomputable def Sk (k : Sm) (τ : ℝ) : Sm := if 1 < τ then scl τ⁻¹ τ⁻¹ k else 0

/-- 控制函数。 -/
noncomputable def gk (hk : Dec a k) (l : List (Fin 3)) (τ : ℝ) : ℝ := if 1 < τ then (hk l).choose * τ⁻¹ else 0

lemma pw_Sk (l : List (Fin 3)) (τ : ℝ) (x : E3) : (pw l (Sk k τ) : E3 → ℝ) x = if 1 < τ then τ⁻¹ * τ⁻¹ ^ l.length * (pw l k : E3 → ℝ) (τ⁻¹ • x) else 0 := by
  unfold Sk; split_ifs
  · rw [pw_scl, scl_apply]
  · rw [map_zero]; rfl

lemma inv_mem : MemLp (fun τ : ℝ => if 1 < τ then τ⁻¹ else 0) 2 (volume : Measure ℝ) := by
  have hm : Measurable fun τ : ℝ => if 1 < τ then τ⁻¹ else 0 := Measurable.ite measurableSet_Ioi measurable_inv measurable_const
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have h1 : IntegrableOn (fun τ : ℝ => τ ^ (-2 : ℝ)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  refine ((integrable_indicator_iff measurableSet_Ioi).2 h1).congr (ae_of_all _ fun τ => ?_)
  show _ = (if 1 < τ then τ⁻¹ else 0) ^ 2
  by_cases h : 1 < τ
  · rw [indicator_of_mem (show τ ∈ Ioi (1 : ℝ) from h), if_pos h, Real.rpow_neg (by linarith), inv_pow]; norm_cast
  · rw [indicator_of_notMem (show τ ∉ Ioi (1 : ℝ) from h), if_neg h]; norm_num

lemma dec_le_one {s : ℝ} (hs : 0 ≤ s) (x : E3) : (1 + ‖x‖) ^ (-s) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)

include ha in
lemma dmk : Dm (volume : Measure ℝ) (Sk k) (gk hk) where
  meas l x := by
    simp only [pw_Sk]
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_inv.mul (measurable_inv.pow_const _)).mul ((sm_cont (pw l k)).measurable.comp (measurable_inv.smul_const x))
  dom l := by
    have := inv_mem.const_mul (hk l).choose
    refine this.congr_norm ?_ (ae_of_all _ fun τ => ?_)
    · exact (Measurable.ite measurableSet_Ioi (measurable_inv.const_mul _) measurable_const).aestronglyMeasurable
    · simp only [gk]; split_ifs <;> simp
  bd l τ x := by
    rw [pw_Sk]; unfold gk
    split_ifs with h
    · have hτ : 0 < τ := by linarith
      obtain ⟨h1, h2⟩ := (hk l).choose_spec
      have hi : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h3 := (h2 (τ⁻¹ • x)).trans (mul_le_of_le_one_right h1 (dec_le_one (by positivity) _))
      calc _ ≤ τ⁻¹ * 1 * (hk l).choose := by gcongr; exact pow_le_one₀ (by positivity) hi
        _ = _ := by ring
    · simp

/-- `H(x) = ∫_1^∞ τ^{-2} k(x/τ) dτ`。 -/
noncomputable def HH (ha : 1 < a) (hk : Dec a k) : Sm := (dmk ha hk).sup inv_mem.toLp []

lemma HH_pw (l : List (Fin 3)) (x : E3) : (pw l (HH ha hk) : E3 → ℝ) x = ∫ τ in Ioi (1 : ℝ), τ⁻¹ ^ (2 + l.length) * (pw l k : E3 → ℝ) (τ⁻¹ • x) := by
  rw [HH, Dm.pw_sup, Dm.sup_apply, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only [pw_Sk]
  by_cases h : 1 < τ
  · rw [indicator_of_mem (show τ ∈ Ioi (1 : ℝ) from h), if_pos h, if_pos h, pow_add]; ring
  · rw [indicator_of_notMem (show τ ∉ Ioi (1 : ℝ) from h), if_neg h, zero_mul]

end one

end FC

end Flow

end ConformalPhi4
