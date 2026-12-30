import ConformalPhi4.Statement
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! B0 二阶置换核的带权本质有界表示。 -/

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal

namespace ConformalPhi4.BMS

/-- `p = 0,1,2` 对应 B0 的三个幂次 `p+1`。 -/
noncomputable def kernelExponent (p : Fin 3) : ℝ := (6 * ((p.val : ℝ) + 1) + 1) / 4

/-- 反射指定的一个坐标。 -/
noncomputable def reflectCoord (i : Fin 3) (x : R3) : R3 :=
  WithLp.toLp 2 fun j => if j = i then -x j else x j

theorem norm_reflectCoord (i : Fin 3) (x : R3) : ‖reflectCoord i x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖(if j = i then -x j else x j)‖ ^ 2 = ‖x j‖ ^ 2
  split_ifs <;> simp

/-- 每个分量存储已经乘上 B0 权重的核。 -/
structure WeightedKernels where
  data : Fin 3 → Lp ℂ ∞ (volume : Measure R3)
  supported : ∀ p, ∀ᵐ x : R3, 1 ≤ ‖x‖ → data p x = 0
  symmetric : ∀ (i p : Fin 3), (fun x => data p (reflectCoord i x)) =ᵐ[volume] (data p : R3 → ℂ)

/-- 三个加权分量的本质上确界取最大值。 -/
noncomputable def WeightedKernels.kernelNorm (w : WeightedKernels) : ℝ := ⨆ p, ‖w.data p‖

theorem WeightedKernels.norm_data_le (w : WeightedKernels) (p : Fin 3) :
    ‖w.data p‖ ≤ w.kernelNorm :=
  le_ciSup (Set.finite_range (fun q : Fin 3 => ‖w.data q‖)).bddAbove p

/-- B5 伸缩的逐分量标度因子至多为 `L^{-1/4}`。 -/
theorem kernelScaleFactor_le (p : Fin 3) {ε L : ℝ} (hε : 0 ≤ ε) (hL : 1 ≤ L) :
    L ^ (2 * ((p.val : ℝ) + 1) * ((3 - ε) / 4) - kernelExponent p) ≤
      L ^ (-(1 / 4) : ℝ) := by
  apply Real.rpow_le_rpow_of_exponent_le hL
  unfold kernelExponent
  have h : 0 ≤ (p.val : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  nlinarith

/-- 恢复未加权的代表，并逐点置零于单位球外。 -/
noncomputable def WeightedKernels.rep (w : WeightedKernels) (p : Fin 3) : R3 → ℂ :=
  (Metric.ball 0 1).indicator fun x =>
    (‖x‖ ^ kernelExponent p)⁻¹ • w.data p x

theorem WeightedKernels.rep_support (w : WeightedKernels) (p : Fin 3) {x : R3}
    (hx : 1 ≤ ‖x‖) : w.rep p x = 0 := by
  refine indicator_of_notMem (fun h => ?_) _
  rw [Metric.mem_ball, dist_zero_right] at h
  exact (not_lt_of_ge hx) h

/-- 恢复未加权的核保持三个坐标反射。 -/
theorem WeightedKernels.rep_reflect (w : WeightedKernels) (i p : Fin 3) :
    (fun x => w.rep p (reflectCoord i x)) =ᵐ[volume] w.rep p := by
  filter_upwards [w.symmetric i p] with x hx
  by_cases hb : ‖x‖ < 1
  · have h₁ : x ∈ Metric.ball (0 : R3) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hb
    have h₂ : reflectCoord i x ∈ Metric.ball (0 : R3) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_reflectCoord] using hb
    rw [WeightedKernels.rep, indicator_of_mem h₁, indicator_of_mem h₂, norm_reflectCoord]
    exact congrArg (fun z : ℂ => (‖x‖ ^ kernelExponent p)⁻¹ • z) hx
  · rw [w.rep_support p (by rw [norm_reflectCoord]; exact le_of_not_gt hb),
      w.rep_support p (le_of_not_gt hb)]

/-- 在去掉原点的零测集后，乘回权重恢复所存储的 `L∞` 分量。 -/
theorem WeightedKernels.weight_rep (w : WeightedKernels) (p : Fin 3) :
    (fun x => (‖x‖ ^ kernelExponent p) • w.rep p x) =ᵐ[volume] (w.data p : R3 → ℂ) := by
  have hne : ∀ᵐ x : R3 ∂volume, x ≠ 0 :=
    compl_mem_ae_iff.2 (measure_singleton (0 : R3))
  filter_upwards [hne, w.supported p] with x hx hw
  by_cases hb : ‖x‖ < 1
  · have hm : x ∈ Metric.ball (0 : R3) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hb
    have hpos : 0 < ‖x‖ ^ kernelExponent p := Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _
    rw [WeightedKernels.rep, indicator_of_mem hm, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · have hb' := le_of_not_gt hb
    rw [w.rep_support p hb', smul_zero, hw hb']

/-- 评估对差变量的依赖时保持核代表的几乎处处相等。 -/
theorem ae_eq_kernel_difference {w w' : R3 → ℂ} (h : w =ᵐ[volume] w') :
    (fun z : R3 × R3 => w (z.1 - z.2)) =ᵐ[(volume : Measure R3).prod volume]
      (fun z : R3 × R3 => w' (z.1 - z.2)) := by
  let μ : Measure R3 := volume
  have hfst : QuasiMeasurePreserving (Prod.fst : R3 × R3 → R3) (μ.prod μ) μ :=
    quasiMeasurePreserving_fst
  exact (hfst.comp (measurePreserving_sub_prod μ μ).quasiMeasurePreserving).ae_eq h

/-- B0 中核只通过差变量进入二重积分，限制到任意积分域也与代表无关。 -/
theorem integral_kernel_difference_congr {w w' : R3 → ℂ} (h : w =ᵐ[volume] w')
    (Y : Set (R3 × R3)) (A : R3 × R3 → ℂ) :
    (∫ z in Y, w (z.1 - z.2) * A z ∂(volume : Measure R3).prod volume) =
      ∫ z in Y, w' (z.1 - z.2) * A z ∂(volume : Measure R3).prod volume :=
  integral_congr_ae ((ae_restrict_of_ae (ae_eq_kernel_difference h)).mono fun z hz => by
    change w (z.1 - z.2) * A z = w' (z.1 - z.2) * A z
    rw [show w (z.1 - z.2) = w' (z.1 - z.2) from hz])

private noncomputable def reflection (i : Fin 3) : R3 ≃ₗ[ℝ] R3 where
  toFun := reflectCoord i
  invFun := reflectCoord i
  left_inv x := by
    ext j
    change (if j = i then -(if j = i then -x j else x j) else
      (if j = i then -x j else x j)) = x j
    split <;> simp_all
  right_inv x := by
    ext j
    change (if j = i then -(if j = i then -x j else x j) else
      (if j = i then -x j else x j)) = x j
    split <;> simp_all
  map_add' x y := by
    ext j
    change (if j = i then -(x j + y j) else x j + y j) =
      (if j = i then -x j else x j) + (if j = i then -y j else y j)
    split <;> simp_all [add_comm]
  map_smul' c x := by
    ext j
    change (if j = i then -(c * x j) else c * x j) =
      c * (if j = i then -x j else x j)
    split <;> simp_all

theorem reflectCoord_qmp (i : Fin 3) :
    QuasiMeasurePreserving (reflectCoord i) (volume : Measure R3) volume :=
  LinearMap.quasiMeasurePreserving volume (reflection i : R3 →ₗ[ℝ] R3)
    (reflection i).isUnit_det'.ne_zero

/-- Coordinate reflection as a Euclidean linear isometry. -/
noncomputable def reflectCoordIso (i : Fin 3) : R3 ≃ₗᵢ[ℝ] R3 where
  toLinearEquiv := reflection i
  norm_map' := norm_reflectCoord i

namespace WeightedKernels

/-- 零核。 -/
noncomputable instance : Zero WeightedKernels where
  zero :=
    { data := fun _ => 0
      supported := fun _ => (Lp.coeFn_zero ℂ ∞ (volume : Measure R3)).mono fun _ h _ => h
      symmetric := fun i _ => ((reflectCoord_qmp i).ae_eq (Lp.coeFn_zero ℂ ∞ volume)).trans
        (Lp.coeFn_zero ℂ ∞ volume).symm }

/-- 零核的未加权代表几乎处处为零。 -/
theorem rep_zero (p : Fin 3) : (0 : WeightedKernels).rep p =ᵐ[volume] (fun _ => 0) := by
  filter_upwards [Lp.coeFn_zero ℂ ∞ (volume : Measure R3)] with x hx
  classical
  unfold WeightedKernels.rep
  by_cases hb : x ∈ Metric.ball (0 : R3) 1
  · rw [indicator_of_mem hb]
    change (‖x‖ ^ kernelExponent p)⁻¹ • ((0 : Lp ℂ ∞ (volume : Measure R3)) : R3 → ℂ) x = 0
    simp only [hx, Pi.zero_apply, smul_zero]
  · exact indicator_of_notMem hb _

/-- 核按分量相加。 -/
noncomputable instance : Add WeightedKernels where
  add w v :=
    { data := fun p => w.data p + v.data p
      supported := fun p => by
        filter_upwards [w.supported p, v.supported p, Lp.coeFn_add (w.data p) (v.data p)]
          with x hw hv huv hx
        rw [huv, Pi.add_apply, hw hx, hv hx, add_zero]
      symmetric := fun i p => by
        let h := Lp.coeFn_add (w.data p) (v.data p)
        exact ((reflectCoord_qmp i).ae_eq h).trans
          (((w.symmetric i p).add (v.symmetric i p)).trans h.symm) }

/-- 核按分量乘以复标量。 -/
noncomputable instance : SMul ℂ WeightedKernels where
  smul c w :=
    { data := fun p => c • w.data p
      supported := fun p => by
        filter_upwards [w.supported p, Lp.coeFn_smul c (w.data p)] with x hw hc hx
        simp [hc, hw hx]
      symmetric := fun i p => by
        let h := Lp.coeFn_smul c (w.data p)
        exact ((reflectCoord_qmp i).ae_eq h).trans
          (((w.symmetric i p).const_smul c).trans h.symm) }

private theorem ae_data_le (w : WeightedKernels) (p : Fin 3) :
    ∀ᵐ x ∂(volume : Measure R3), ‖w.data p x‖ ≤ ‖w.data p‖ := by
  simpa only [Lp.norm_def, lpNorm, if_pos (Lp.aestronglyMeasurable (w.data p))] using
    (ae_le_lpNorm_exponent_top (Lp.memLp (w.data p)))

/-- B5 伸缩在已加权的等价类上的代表。 -/
noncomputable def dilatedData (L Δ : ℝ) (w : WeightedKernels) (p : Fin 3) (x : R3) : ℂ :=
  L ^ (2 * ((p.val : ℝ) + 1) * Δ - kernelExponent p) • w.data p (L • x)

private theorem dilatedData_bound (L Δ : ℝ) (hL : 1 ≤ L) (w : WeightedKernels) (p : Fin 3) :
    ∀ᵐ x ∂(volume : Measure R3), ‖dilatedData L Δ w p x‖ ≤
      L ^ (2 * ((p.val : ℝ) + 1) * Δ - kernelExponent p) * ‖w.data p‖ := by
  have hpos : 0 < L := zero_lt_one.trans_le hL
  filter_upwards [(quasiMeasurePreserving_smul volume hpos.ne').ae (w.ae_data_le p)] with x hx
  rw [dilatedData, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  exact mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hpos.le _)

private theorem memLp_dilatedData (L Δ : ℝ) (hL : 1 ≤ L) (w : WeightedKernels) (p : Fin 3) :
    MemLp (dilatedData L Δ w p) ∞ volume := by
  apply memLp_top_of_bound _ _ (dilatedData_bound L Δ hL w p)
  exact ((Lp.aestronglyMeasurable (w.data p)).comp_quasiMeasurePreserving
    (quasiMeasurePreserving_smul volume (zero_lt_one.trans_le hL).ne')).const_smul
      (L ^ (2 * ((p.val : ℝ) + 1) * Δ - kernelExponent p) : ℝ)

/-- B5 的核伸缩，球外支集和坐标反射保持。 -/
noncomputable def dilate (L Δ : ℝ) (hL : 1 ≤ L) (w : WeightedKernels) : WeightedKernels where
  data p := (memLp_dilatedData L Δ hL w p).toLp (dilatedData L Δ w p)
  supported p := by
    have hpos : 0 < L := zero_lt_one.trans_le hL
    filter_upwards [MemLp.coeFn_toLp (memLp_dilatedData L Δ hL w p),
      (quasiMeasurePreserving_smul volume hpos.ne').ae (w.supported p)] with x hx hw hnorm
    have hb : 1 ≤ ‖L • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      exact one_le_mul_of_one_le_of_one_le hL hnorm
    simp [hx, dilatedData, hw hb]
  symmetric i p := by
    have hpos : 0 < L := zero_lt_one.trans_le hL
    have h := MemLp.coeFn_toLp (memLp_dilatedData L Δ hL w p)
    refine ((reflectCoord_qmp i).ae_eq h).trans ?_
    apply Filter.EventuallyEq.trans _ h.symm
    filter_upwards [(quasiMeasurePreserving_smul volume hpos.ne').ae (w.symmetric i p)] with x hx
    have he : L • reflectCoord i x = reflectCoord i (L • x) := by
      change L • reflection i x = reflection i (L • x)
      rw [map_smul]
    simp [dilatedData, he, hx]

/-- B5 的全核范数收缩。 -/
theorem dilate_kernelNorm_le {ε L : ℝ} (hε : 0 ≤ ε) (hL : 1 ≤ L) (w : WeightedKernels) :
    (dilate L ((3 - ε) / 4) hL w).kernelNorm ≤ L ^ (-(1 / 4) : ℝ) * w.kernelNorm := by
  unfold kernelNorm at ⊢
  apply ciSup_le
  intro p
  have h : ‖(dilate L ((3 - ε) / 4) hL w).data p‖ ≤
      L ^ (2 * ((p.val : ℝ) + 1) * ((3 - ε) / 4) - kernelExponent p) * ‖w.data p‖ := by
    rw [dilate, Lp.norm_toLp, eLpNorm_exponent_top]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (eLpNormEssSup_le_of_ae_bound (dilatedData_bound L _ hL w p))
  exact h.trans (mul_le_mul (kernelScaleFactor_le p hε hL) (w.norm_data_le p)
    (norm_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hL) _))

end WeightedKernels

abbrev KernelData := Fin 3 → Lp ℂ ∞ (volume : Measure R3)

/-- 保留反射和支集的核空间是三个加权等价类的线性子空间。 -/
noncomputable def kernelSpace : Submodule ℝ KernelData where
  carrier := {d | ∃ w : WeightedKernels, w.data = d}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, rfl⟩
  smul_mem' := by
    rintro c _ ⟨u, rfl⟩
    exact ⟨(c : ℂ) • u, rfl⟩

/-- 由三个加权等价类的线性子空间回到 B0 的核表示。 -/
noncomputable def toWeighted (w : kernelSpace) : WeightedKernels := w.property.choose

theorem toWeighted_data (w : kernelSpace) : (toWeighted w).data = w.val :=
  w.property.choose_spec

noncomputable def ofWeighted (w : WeightedKernels) : kernelSpace := ⟨w.data, w, rfl⟩

@[ext] theorem weighted_ext {u v : WeightedKernels} (h : u.data = v.data) : u = v := by
  cases u
  cases v
  cases h
  rfl

theorem toWeighted_ofWeighted (w : WeightedKernels) : toWeighted (ofWeighted w) = w :=
  weighted_ext (toWeighted_data _)

theorem norm_ofWeighted (w : WeightedKernels) : ‖ofWeighted w‖ = w.kernelNorm := by
  change ‖w.data‖ = w.kernelNorm
  refine le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg ((norm_nonneg (w.data 0)).trans (w.norm_data_le 0))).2
      w.norm_data_le
  · exact ciSup_le fun p => norm_le_pi_norm w.data p

/-- 加权代表的伸缩在等价类上与点值表达式几乎处处一致。 -/
private theorem dilate_data_ae {L : ℝ} (hL : 1 ≤ L) (Δ : ℝ) (w : WeightedKernels) (p : Fin 3) :
    ((w.dilate L Δ hL).data p : R3 → ℂ) =ᵐ[volume] w.dilatedData L Δ p := by
  exact MemLp.coeFn_toLp (WeightedKernels.memLp_dilatedData L Δ hL w p)

/-- B5 的伸缩是核空间上的实线性映射。 -/
noncomputable def kernelDilation {L : ℝ} (hL : 1 ≤ L) (Δ : ℝ) :
    kernelSpace →ₗ[ℝ] kernelSpace where
  toFun w := ofWeighted ((toWeighted w).dilate L Δ hL)
  map_add' u v := by
    apply Subtype.ext
    funext p
    apply Lp.ext
    let w₁ := toWeighted u
    let w₂ := toWeighted v
    let w := toWeighted (u + v)
    have hw : w.data p = w₁.data p + w₂.data p := by
      simp only [w, w₁, w₂, toWeighted_data]
      rfl
    have hpos : 0 < L := zero_lt_one.trans_le hL
    have hs : ∀ᵐ x : R3, w.data p (L • x) = w₁.data p (L • x) + w₂.data p (L • x) := by
      rw [hw]
      exact (quasiMeasurePreserving_smul volume hpos.ne').ae_eq
        (Lp.coeFn_add (w₁.data p) (w₂.data p))
    change ((w.dilate L Δ hL).data p : R3 → ℂ) =ᵐ[volume]
      ((w₁.dilate L Δ hL).data p + (w₂.dilate L Δ hL).data p : Lp ℂ ∞ volume)
    filter_upwards [dilate_data_ae hL Δ w p, dilate_data_ae hL Δ w₁ p, dilate_data_ae hL Δ w₂ p,
      Lp.coeFn_add ((w₁.dilate L Δ hL).data p) ((w₂.dilate L Δ hL).data p), hs]
      with x hx h₁ h₂ hadd hsx
    rw [hx, hadd, Pi.add_apply, h₁, h₂]
    simp only [WeightedKernels.dilatedData, hsx, smul_add]
  map_smul' c u := by
    apply Subtype.ext
    funext p
    apply Lp.ext
    let w₁ := toWeighted u
    let w := toWeighted (c • u)
    have hw : w.data p = c • w₁.data p := by
      simp only [w, w₁, toWeighted_data]
      rfl
    have hpos : 0 < L := zero_lt_one.trans_le hL
    have hs : ∀ᵐ x : R3, w.data p (L • x) = c • w₁.data p (L • x) := by
      rw [hw]
      exact (quasiMeasurePreserving_smul volume hpos.ne').ae_eq (Lp.coeFn_smul c (w₁.data p))
    change ((w.dilate L Δ hL).data p : R3 → ℂ) =ᵐ[volume]
      (c • (w₁.dilate L Δ hL).data p : Lp ℂ ∞ volume)
    filter_upwards [dilate_data_ae hL Δ w p, dilate_data_ae hL Δ w₁ p,
      Lp.coeFn_smul c ((w₁.dilate L Δ hL).data p), hs] with x hx h₁ hsmul hsx
    rw [hx, hsmul, Pi.smul_apply, h₁]
    simp only [WeightedKernels.dilatedData, hsx]
    exact smul_comm _ _ _

theorem kernelDilation_bound {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε) (w : kernelSpace) :
    ‖kernelDilation hL ((3 - ε) / 4) w‖ ≤ L ^ (-(1 / 4) : ℝ) * ‖w‖ := by
  change ‖ofWeighted ((toWeighted w).dilate L ((3 - ε) / 4) hL)‖ ≤ _
  rw [norm_ofWeighted]
  have hw : ‖w‖ = (toWeighted w).kernelNorm := by
    have h := norm_ofWeighted (toWeighted w)
    rw [show ofWeighted (toWeighted w) = w from Subtype.ext (toWeighted_data w)] at h
    exact h
  rw [hw]
  exact (toWeighted w).dilate_kernelNorm_le hε hL

end ConformalPhi4.BMS
