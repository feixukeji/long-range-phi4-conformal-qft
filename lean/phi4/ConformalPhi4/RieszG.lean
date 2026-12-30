/-
`∫ (∂^α 𝒩_T)(z) C(v - z) dz = ∫_T^∞ (∂^α Q_τ)(v) dτ`，`C(v) = ∫_0^∞ Q_τ(v) dτ`。
-/
import ConformalPhi4.RieszW

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal Convolution RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

namespace CD

variable (D : CD)

/-- `C(v) = ∫_0^∞ Q_τ(v) dτ`。 -/
noncomputable def Cw (v : E3) : ℝ := ∫ τ in Ioi (0 : ℝ), (D.Qt τ : E3 → ℝ) v

lemma pwP_meas (α : List (Fin 3)) : Measurable fun q : ℝ × E3 => q.1 ^ (-(2 * D.Δ + 1 + α.length)) * (pw α D.ug : E3 → ℝ) (q.1⁻¹ • q.2) :=
  (measurable_fst.pow_const _).mul ((sm_cont _).measurable.comp ((measurable_inv.comp measurable_fst).smul measurable_snd))

lemma U0_meas : Measurable D.U0 := by
  have h : StronglyMeasurable fun q : E3 × ℝ => q.2 ^ (-(2 * D.Δ + 1)) * (D.ug : E3 → ℝ) (q.2⁻¹ • q.1) := by
    refine Measurable.stronglyMeasurable ?_
    exact (measurable_snd.pow_const _).mul ((sm_cont _).measurable.comp ((measurable_inv.comp measurable_snd).smul measurable_fst))
  exact (h.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

variable (hrad : Rad (D.g : E3 → ℝ))

include hrad in
lemma U0_ae (v : E3) : ∀ᵐ w : E3, D.U0 (v - w) = UU (2 * D.Δ) D.ug e1 * eu (v - w) ^ (-(2 * D.Δ)) := by
  have : ∀ᵐ w : E3, w ≠ v := by simp [ae_iff, measure_singleton]
  filter_upwards [this] with w hw
  rw [U0, UU_eq (D.ug_rad hrad) (sub_ne_zero.2 (Ne.symm hw)), mul_comm]

include hrad in
lemma WU_int (v : E3) : Integrable (fun w => ‖(D.Wρ : E3 → ℝ) w‖ * D.U0 (v - w)) volume := by
  have h1 := (Kc_int D.Wρ_cs (a := 2 * D.Δ) (by linarith [D.b1]) D.b3 v).comp_sub_left v
  simp only [sub_sub_cancel] at h1
  refine ((h1.norm).const_mul (UU (2 * D.Δ) D.ug e1)).congr ?_
  filter_upwards [D.U0_ae hrad v] with w hw
  rw [hw, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (eu_nonneg _) _)]; ring

include hrad in
lemma Cw_eq (v : E3) : D.Cw v = ∫ w, (D.Wρ : E3 → ℝ) w * D.U0 (v - w) := by
  set f : E3 × ℝ → ℝ := fun q => (D.Wρ : E3 → ℝ) q.1 * (q.2 ^ (-(2 * D.Δ + 1)) * (D.ug : E3 → ℝ) (q.2⁻¹ • (v - q.1))) with hf
  have hfm : AEStronglyMeasurable f (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (((sm_cont _).measurable.comp measurable_fst).mul ((measurable_snd.pow_const _).mul ((sm_cont _).measurable.comp
      ((measurable_inv.comp measurable_snd).smul (measurable_const.sub measurable_fst))))).aestronglyMeasurable
  have hae : ∀ᵐ w : E3, w ≠ v := by simp [ae_iff, measure_singleton]
  have hfi : Integrable f (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hfm]
    refine ⟨?_, (D.WU_int hrad v).congr (ae_of_all _ fun w => ?_)⟩
    · filter_upwards [hae] with w hw
      exact (UU_int (by linarith [D.b1]) D.ug_cs (sub_ne_zero.2 (Ne.symm hw))).const_mul ((D.Wρ : E3 → ℝ) w)
    · show _ = ∫ τ in Ioi (0 : ℝ), ‖(D.Wρ : E3 → ℝ) w * (τ ^ (-(2 * D.Δ + 1)) * (D.ug : E3 → ℝ) (τ⁻¹ • (v - w)))‖
      show ‖(D.Wρ : E3 → ℝ) w‖ * ∫ τ in Ioi (0 : ℝ), _ = _
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) => ?_
      show ‖(D.Wρ : E3 → ℝ) w‖ * _ = ‖(D.Wρ : E3 → ℝ) w * _‖
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hτ.le _) (D.ug_nonneg _))]
  have h1 : D.Cw v = ∫ τ in Ioi (0 : ℝ), ∫ w, f (w, τ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) => ?_
    show (D.Qt τ : E3 → ℝ) v = _
    rw [D.Qt_eq hτ, cvl_apply D.Wρ_cs]
    rfl
  rw [h1, ← integral_integral_swap (f := fun w τ => f (w, τ)) hfi]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show ∫ τ in Ioi (0 : ℝ), (D.Wρ : E3 → ℝ) w * _ = _
  rw [integral_const_mul]; rfl

include hrad in
/-- `𝒩_T` 的衰减，常数依赖 `T`。 -/
lemma NT_dec' (α : List (Fin 3)) {T : ℝ} (hT : 0 < T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E3, |(pw α (D.NT T) : E3 → ℝ) x| ≤ C * (1 + ‖x‖) ^ (-(6 - 2 * D.Δ)) := by
  obtain ⟨C, hC, h1⟩ := D.NT_bd hrad α
  have hs : 0 < 6 - 2 * D.Δ := by linarith [D.b3]
  set m := min 1 T⁻¹ with hm
  have hm0 : 0 < m := lt_min one_pos (inv_pos.2 hT)
  refine ⟨C * T⁻¹ ^ (3 + α.length) * m ^ (-(6 - 2 * D.Δ)), by positivity, fun x => (h1 T hT x).trans ?_⟩
  rw [mul_assoc _ (m ^ _), ← Real.mul_rpow hm0.le (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) (by positivity)
  rw [mul_add, mul_one]
  exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))

include hrad in
/-- **给定 `φ` 时最粗的场的条件期望**的协方差恒等式。 -/
theorem cov_NT (α : List (Fin 3)) {T : ℝ} (hT : 0 < T) (v : E3) :
    Integrable (fun z => (pw α (D.NT T) : E3 → ℝ) z * D.Cw (v - z)) volume ∧
      ∫ z, (pw α (D.NT T) : E3 → ℝ) z * D.Cw (v - z) = ∫ τ in Ioi T, (pw α (D.Qt τ) : E3 → ℝ) v := by
  obtain ⟨C, hC, h1⟩ := D.NT_dec' hrad α hT
  have hu0 := UU_pos (by linarith [D.b1] : 0 < 2 * D.Δ) D.ug_cs D.ug_nonneg D.ug_zero
  obtain ⟨M, hM0, hM⟩ := conv_bd (by linarith [D.b1] : 0 ≤ 2 * D.Δ) D.b3 (s := 6 - 2 * D.Δ) (by linarith [D.b3])
  -- `z`、`w` 的 Fubini
  set f : E3 × E3 → ℝ := fun q => (pw α (D.NT T) : E3 → ℝ) q.1 * ((D.Wρ : E3 → ℝ) q.2 * D.U0 (v - q.2 - q.1)) with hf
  have hfm : AEStronglyMeasurable f (volume.prod volume) :=
    (((sm_cont _).measurable.comp measurable_fst).mul (((sm_cont _).measurable.comp measurable_snd).mul
      (D.U0_meas.comp ((measurable_const.sub measurable_snd).sub measurable_fst)))).aestronglyMeasurable
  have hb : ∀ w : E3, Integrable (fun z => ‖(pw α (D.NT T) : E3 → ℝ) z‖ * D.U0 (w - z)) volume ∧
      ∫ z, ‖(pw α (D.NT T) : E3 → ℝ) z‖ * D.U0 (w - z) ≤ C * UU (2 * D.Δ) D.ug e1 * M := fun w => by
    have hae : ∀ᵐ z : E3, ‖(pw α (D.NT T) : E3 → ℝ) z‖ * D.U0 (w - z) ≤ C * UU (2 * D.Δ) D.ug e1 * (eu (w - z) ^ (-(2 * D.Δ)) * (1 + ‖z‖) ^ (-(6 - 2 * D.Δ))) := by
      filter_upwards [D.U0_ae hrad w] with z hz
      rw [hz, Real.norm_eq_abs]
      calc _ ≤ (C * (1 + ‖z‖) ^ (-(6 - 2 * D.Δ))) * (UU (2 * D.Δ) D.ug e1 * eu (w - z) ^ (-(2 * D.Δ))) :=
            mul_le_mul_of_nonneg_right (h1 z) (mul_nonneg hu0.le (Real.rpow_nonneg (eu_nonneg _) _))
        _ = _ := by ring
    have hi := (hM w).1.const_mul (C * UU (2 * D.Δ) D.ug e1)
    have hin : Integrable (fun z => ‖(pw α (D.NT T) : E3 → ℝ) z‖ * D.U0 (w - z)) volume := by
      refine hi.mono' (((sm_cont _).norm.measurable.mul (D.U0_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
      filter_upwards [hae] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (D.U0_nonneg _))]; exact hz
    refine ⟨hin, (integral_mono_ae hin hi hae).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM w).2 (by positivity)
  have hfn : ∀ z w, ‖f (z, w)‖ = ‖(D.Wρ : E3 → ℝ) w‖ * (‖(pw α (D.NT T) : E3 → ℝ) z‖ * D.U0 (v - w - z)) := fun z w => by
    show ‖(pw α (D.NT T) : E3 → ℝ) z * ((D.Wρ : E3 → ℝ) w * D.U0 (v - w - z))‖ = _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (D.U0_nonneg _)]; ring
  have hfi : Integrable f (volume.prod volume) := by
    rw [integrable_prod_iff' hfm]
    refine ⟨ae_of_all _ fun w => ?_, ?_⟩
    · refine ((hb (v - w)).1.const_mul ‖(D.Wρ : E3 → ℝ) w‖).mono' ?_ (ae_of_all _ fun z => (hfn z w).le)
      exact (((sm_cont (pw α (D.NT T))).measurable).mul ((D.U0_meas.comp (measurable_const.sub measurable_id : Measurable fun z : E3 => v - w - z)).const_mul ((D.Wρ : E3 → ℝ) w))).aestronglyMeasurable
    · refine (((sm_i D.Wρ_cs).norm).mul_const (C * UU (2 * D.Δ) D.ug e1 * M)).mono' (hfm.norm.prod_swap.integral_prod_right') (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      simp only [hfn]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb (v - w)).2 (norm_nonneg _)
  have e1 : ∀ z, (pw α (D.NT T) : E3 → ℝ) z * D.Cw (v - z) = ∫ w, f (z, w) := fun z => by
    rw [D.Cw_eq hrad, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show _ = (pw α (D.NT T) : E3 → ℝ) z * ((D.Wρ : E3 → ℝ) w * D.U0 (v - w - z))
    rw [sub_right_comm]
  simp only [e1]
  refine ⟨hfi.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun z w => f (z, w)) hfi]
  have e2 : ∀ w, ∫ z, f (z, w) = (D.Wρ : E3 → ℝ) w * ∫ σ in Ioi T, (pw α (D.Pt σ) : E3 → ℝ) (v - w) := fun w => by
    rw [← D.U0_NT hrad α hT, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show (pw α (D.NT T) : E3 → ℝ) z * ((D.Wρ : E3 → ℝ) w * D.U0 (v - w - z)) = _; ring
  simp only [e2]
  -- `w`、`σ` 的 Fubini
  obtain ⟨K, hK⟩ := (sm_cont (pw α D.ug)).bounded_above_of_compact_support (pw_cpt D.ug_cs α)
  set g : E3 × ℝ → ℝ := fun q => (D.Wρ : E3 → ℝ) q.1 * (q.2 ^ (-(2 * D.Δ + 1 + α.length)) * (pw α D.ug : E3 → ℝ) (q.2⁻¹ • (v - q.1))) with hg
  have hgm : AEStronglyMeasurable g (volume.prod (volume.restrict (Ioi T))) :=
    (((sm_cont _).measurable.comp measurable_fst).mul ((measurable_snd.pow_const _).mul ((sm_cont _).measurable.comp
      ((measurable_inv.comp measurable_snd).smul (measurable_const.sub measurable_fst))))).aestronglyMeasurable
  have hexp : -(2 * D.Δ + 1 + (α.length : ℝ)) < -1 := by have : (0 : ℝ) ≤ α.length := Nat.cast_nonneg _; linarith [D.b1]
  have hp : IntegrableOn (fun σ : ℝ => σ ^ (-(2 * D.Δ + 1 + (α.length : ℝ))) * K) (Ioi T) := (integrableOn_Ioi_rpow_of_lt hexp hT).mul_const K
  have hgi : Integrable g (volume.prod (volume.restrict (Ioi T))) := by
    refine ((sm_i D.Wρ_cs).norm.mul_prod hp).mono' hgm ?_
    have hm2 : MeasurableSet (univ ×ˢ Ioi T : Set (E3 × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioi
    have hr : (volume : Measure E3).prod (volume.restrict (Ioi T)) = ((volume : Measure E3).prod volume).restrict (univ ×ˢ Ioi T) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hr]
    refine (ae_restrict_iff' hm2).2 (ae_of_all _ fun q hq => ?_)
    have hσ : 0 < q.2 := hT.trans hq.2
    show ‖(D.Wρ : E3 → ℝ) q.1 * (q.2 ^ (-(2 * D.Δ + 1 + (α.length : ℝ))) * (pw α D.ug : E3 → ℝ) (q.2⁻¹ • (v - q.1)))‖ ≤ ‖(D.Wρ : E3 → ℝ) q.1‖ * (q.2 ^ (-(2 * D.Δ + 1 + (α.length : ℝ))) * K)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hσ.le _)]
    gcongr; exact hK _
  have e3 : ∀ w, (D.Wρ : E3 → ℝ) w * ∫ σ in Ioi T, (pw α (D.Pt σ) : E3 → ℝ) (v - w) = ∫ σ in Ioi T, g (w, σ) := fun w => by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ (hσ : T < σ) => ?_
    show _ = (D.Wρ : E3 → ℝ) w * _
    rw [D.pw_Pt α (hT.trans hσ)]
  simp only [e3]
  rw [integral_integral_swap (f := fun w σ => g (w, σ)) hgi]
  refine setIntegral_congr_fun measurableSet_Ioi fun σ (hσ : T < σ) => ?_
  have hσ0 := hT.trans hσ
  show _ = (pw α (D.Qt σ) : E3 → ℝ) v
  rw [D.Qt_eq hσ0, pw_cvl_right D.Wρ_cs, cvl_apply D.Wρ_cs]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show (D.Wρ : E3 → ℝ) w * _ = (D.Wρ : E3 → ℝ) w * (pw α (D.Pt σ) : E3 → ℝ) (v - w)
  rw [D.pw_Pt α hσ0]

end CD

end FC

end Flow

end ConformalPhi4
