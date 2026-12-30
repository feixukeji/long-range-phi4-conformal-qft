/-
Riesz 核的复合：`∫ |y-z|^{-b} |z-w|^{-a} dz = c |y-w|^{-1}`（`a + b = 4`，`1 < a, b < 3`），
于是 `|·|^{-b} * |·|^{-a} * (-Δκ) = c κ`。
-/
import ConformalPhi4.RieszK
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal Convolution

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

abbrev R3' := EuclideanSpace ℝ (Fin 3)

lemma eu_ofLp (v : R3') : eu (WithLp.ofLp v) = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, eu, r2]; congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

/-- 欧氏长度相同的两点由一个保测的线性等距相联系。 -/
theorem ex_rot {x x' : E3} (h : eu x = eu x') : ∃ R : E3 ≃ᵐ E3, MeasurePreserving R volume volume ∧ (∀ y z, eu (R y - R z) = eu (y - z)) ∧ R 0 = 0 ∧ R x = x' := by
  set v : R3' := WithLp.toLp 2 x with hv
  set w : R3' := WithLp.toLp 2 x' with hw
  have h1 : ‖v‖ = ‖w‖ := by rw [← eu_ofLp, ← eu_ofLp]; exact h
  set T : R3' ≃ₗᵢ[ℝ] R3' := (ℝ ∙ (v - w))ᗮ.reflection with hT
  have h2 : T v = w := Submodule.reflection_sub h1
  set e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) with he
  have he1 : MeasurePreserving e.symm volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  refine ⟨(e.trans T.toMeasurableEquiv).trans e.symm, ?_, fun y z => ?_, ?_, ?_⟩
  · exact (he1.symm.trans T.measurePreserving).trans he1
  · have k1 : ((e.trans T.toMeasurableEquiv).trans e.symm) y - ((e.trans T.toMeasurableEquiv).trans e.symm) z = WithLp.ofLp (T (WithLp.toLp 2 y - WithLp.toLp 2 z)) := by
      rw [map_sub]; rfl
    rw [k1, eu_ofLp, T.norm_map, ← eu_ofLp]; rfl
  · show WithLp.ofLp (T (WithLp.toLp 2 (0 : E3))) = 0
    rw [WithLp.toLp_zero, map_zero, WithLp.ofLp_zero]
  · show WithLp.ofLp (T v) = x'
    rw [h2]

/-- 径向且齐次的函数是幂函数。 -/
lemma hom_rad {F : E3 → ℝ} {p : ℝ} (h1 : ∀ x x', eu x = eu x' → F x = F x') (h2 : ∀ (t : ℝ) (x : E3), 0 < t → F (t • x) = t ^ p * F x) {e : E3} (he : eu e = 1)
    {x : E3} (hx : x ≠ 0) : F x = eu x ^ p * F e := by
  have h0 := eu_pos hx
  rw [← h2 (eu x) e h0]
  exact h1 _ _ (by rw [eu_smul h0.le, he, mul_one])

/-- 单位向量。 -/
def e1 : E3 := Pi.single 0 1
lemma eu_e1 : eu e1 = 1 := by simp [eu, r2, e1, Pi.single_apply]
lemma e1_ne : e1 ≠ 0 := fun h => by have := eu_e1; rw [h] at this; simp [eu, r2] at this

section comp

variable {a b : ℝ} (ha : 1 < a) (ha' : a < 3) (hb : 1 < b) (hb' : b < 3) (hab : a + b = 4)

/-- 被积函数。 -/
noncomputable def Fi (a b : ℝ) (y w z : E3) : ℝ := eu (y - z) ^ (-b) * eu (z - w) ^ (-a)

lemma Fi_nonneg (y w z : E3) : 0 ≤ Fi a b y w z := mul_nonneg (Real.rpow_nonneg (eu_nonneg _) _) (Real.rpow_nonneg (eu_nonneg _) _)

lemma eu_tri (x y : E3) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y

include ha ha' hb hb' hab in
lemma Fi_int {y w : E3} (hyw : y ≠ w) : Integrable (Fi a b y w) volume := by
  set d := ‖y - w‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hyw)
  have hm : ∀ s : ℝ, Measurable fun z : E3 => ‖z‖ ^ s := fun s => measurable_norm.pow_const s
  -- 三个控制函数
  have I1 : Integrable (fun z : E3 => (Metric.closedBall (0 : E3) (d / 2)).indicator (fun z => ‖z‖ ^ (-a)) (z - w)) volume :=
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (int_near ha' _)).comp_sub_right w
  have I2 : Integrable (fun z : E3 => (Metric.closedBall (0 : E3) (d / 2)).indicator (fun z => ‖z‖ ^ (-b)) (y - z)) volume :=
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (int_near hb' _)).comp_sub_left y
  have hmf : MeasurableSet {x : E3 | d / 2 ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have I3 : Integrable (fun z : E3 => ({x : E3 | d / 2 ≤ ‖x‖}).indicator (fun z => ‖z‖ ^ (-4 : ℝ)) (z - w)) volume :=
    ((integrable_indicator_iff hmf).2 (int_far (by norm_num) (by positivity))).comp_sub_right w
  have I4 : Integrable (fun z : E3 => ({x : E3 | d / 2 ≤ ‖x‖}).indicator (fun z => ‖z‖ ^ (-4 : ℝ)) (y - z)) volume :=
    ((integrable_indicator_iff hmf).2 (int_far (by norm_num) (by positivity))).comp_sub_left y
  refine Integrable.mono' (((I1.const_mul ((d / 2) ^ (-b))).add (I2.const_mul ((d / 2) ^ (-a)))).add (I3.add I4)) ?_ (ae_of_all _ fun z => ?_)
  · exact (((eu_meas _).comp (measurable_const.sub measurable_id)).mul ((eu_meas _).comp (measurable_id.sub_const _))).aestronglyMeasurable
  rw [Real.norm_of_nonneg (Fi_nonneg _ _ _)]
  have hle : Fi a b y w z ≤ ‖y - z‖ ^ (-b) * ‖z - w‖ ^ (-a) :=
    mul_le_mul (eu_rpow_le (by linarith) _) (eu_rpow_le (by linarith) _) (Real.rpow_nonneg (eu_nonneg _) _) (by positivity)
  refine hle.trans ?_
  have n1 : 0 ≤ (Metric.closedBall (0 : E3) (d / 2)).indicator (fun z => ‖z‖ ^ (-a)) (z - w) := indicator_nonneg (fun _ _ => by positivity) _
  have n2 : 0 ≤ (Metric.closedBall (0 : E3) (d / 2)).indicator (fun z => ‖z‖ ^ (-b)) (y - z) := indicator_nonneg (fun _ _ => by positivity) _
  have n3 : 0 ≤ ({x : E3 | d / 2 ≤ ‖x‖}).indicator (fun z => ‖z‖ ^ (-4 : ℝ)) (z - w) := indicator_nonneg (fun _ _ => by positivity) _
  have n4 : 0 ≤ ({x : E3 | d / 2 ≤ ‖x‖}).indicator (fun z => ‖z‖ ^ (-4 : ℝ)) (y - z) := indicator_nonneg (fun _ _ => by positivity) _
  have hd1 : 0 ≤ (d / 2) ^ (-b) := by positivity
  have hd2 : 0 ≤ (d / 2) ^ (-a) := by positivity
  have htri : d ≤ ‖y - z‖ + ‖z - w‖ := by have := norm_add_le (y - z) (z - w); rwa [sub_add_sub_cancel] at this
  show _ ≤ (d / 2) ^ (-b) * _ + (d / 2) ^ (-a) * _ + (({x : E3 | d / 2 ≤ ‖x‖}).indicator (fun z => ‖z‖ ^ (-4 : ℝ)) (z - w) + ({x : E3 | d / 2 ≤ ‖x‖}).indicator (fun z => ‖z‖ ^ (-4 : ℝ)) (y - z))
  by_cases h1 : ‖z - w‖ ≤ d / 2
  · have h2 : d / 2 ≤ ‖y - z‖ := by linarith
    have h3 : ‖y - z‖ ^ (-b) ≤ (d / 2) ^ (-b) := Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
    rw [indicator_of_mem (show z - w ∈ Metric.closedBall (0 : E3) (d / 2) by simpa using h1)]
    have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ‖z - w‖ ^ (-a))
    nlinarith [mul_nonneg hd2 n2]
  by_cases h2 : ‖y - z‖ ≤ d / 2
  · have h3 : ‖z - w‖ ^ (-a) ≤ (d / 2) ^ (-a) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rw [indicator_of_mem (show y - z ∈ Metric.closedBall (0 : E3) (d / 2) by simpa using h2)]
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ‖y - z‖ ^ (-b))
    nlinarith [mul_nonneg hd1 n1]
  push Not at h1 h2
  rw [indicator_of_mem (show z - w ∈ {x : E3 | d / 2 ≤ ‖x‖} from h1.le), indicator_of_mem (show y - z ∈ {x : E3 | d / 2 ≤ ‖x‖} from h2.le)]
  have p0 : 0 < ‖z - w‖ := by linarith
  have q0 : 0 < ‖y - z‖ := by linarith
  have key : ‖y - z‖ ^ (-b) * ‖z - w‖ ^ (-a) ≤ ‖z - w‖ ^ (-4 : ℝ) + ‖y - z‖ ^ (-4 : ℝ) := by
    rcases le_total ‖z - w‖ ‖y - z‖ with h | h
    · calc _ ≤ ‖z - w‖ ^ (-b) * ‖z - w‖ ^ (-a) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos p0 h (by linarith)) (by positivity)
        _ = ‖z - w‖ ^ (-4 : ℝ) := by rw [← Real.rpow_add p0]; congr 1; linarith
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · calc _ ≤ ‖y - z‖ ^ (-b) * ‖y - z‖ ^ (-a) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos q0 h (by linarith)) (by positivity)
        _ = ‖y - z‖ ^ (-4 : ℝ) := by rw [← Real.rpow_add q0]; congr 1; linarith
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  nlinarith [mul_nonneg hd1 n1, mul_nonneg hd2 n2]

/-- 复合常数。 -/
noncomputable def cF (a b : ℝ) : ℝ := ∫ z, Fi a b e1 0 z

include ha ha' hb hb' hab in
lemma cF_pos : 0 < cF a b := by
  have hI := Fi_int ha ha' hb hb' hab e1_ne
  rw [cF, integral_pos_iff_support_of_nonneg (fun z => Fi_nonneg _ _ _) hI]
  have h1 : ({0, e1} : Set E3)ᶜ ⊆ Function.support (Fi a b e1 0) := fun z hz => by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    exact (mul_pos (Real.rpow_pos_of_pos (eu_pos (sub_ne_zero.2 (Ne.symm hz.2))) _) (Real.rpow_pos_of_pos (eu_pos (sub_ne_zero.2 hz.1)) _)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono h1)
  have h2 : volume (({0, e1} : Set E3)) = 0 := (Set.toFinite _).measure_zero _
  rw [measure_compl₀ (Set.toFinite _).measurableSet.nullMeasurableSet (by rw [h2]; simp), h2, tsub_zero]
  simp

include hab in
/-- **Riesz 核的复合。** -/
theorem riesz_comp {y w : E3} (hyw : y ≠ w) : ∫ z, Fi a b y w z = cF a b * eu (y - w) ^ (-1 : ℝ) := by
  set G : E3 → ℝ := fun x => ∫ z, Fi a b x 0 z with hG
  have h0 : ∫ z, Fi a b y w z = G (y - w) := by
    rw [hG, ← integral_add_right_eq_self (μ := (volume : Measure E3)) (Fi a b y w) w]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Fi, sub_zero, add_sub_cancel_right]
    rw [show y - (z + w) = y - w - z by abel]
  rw [h0, hom_rad (F := G) (p := -1) (fun x x' h => ?_) (fun t x ht => ?_) eu_e1 (sub_ne_zero.2 hyw), mul_comm]; rfl
  · obtain ⟨R, h1, h2, h3, h4⟩ := ex_rot h
    rw [hG]
    show ∫ z, Fi a b x 0 z = ∫ z, Fi a b x' 0 z
    rw [← h1.integral_comp' (Fi a b x' 0)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = Fi a b x' 0 (R z)
    rw [Fi, Fi, ← h4, h2]
    have := h2 z 0
    rw [h3] at this
    rw [this]
  · show ∫ z, Fi a b (t • x) 0 z = t ^ (-1 : ℝ) * ∫ z, Fi a b x 0 z
    have k1 := Measure.integral_comp_smul (volume : Measure E3) (Fi a b (t • x) 0) t
    rw [fr3, abs_of_pos (by positivity), smul_eq_mul] at k1
    have k2 : ∀ z, Fi a b (t • x) 0 (t • z) = t ^ (-4 : ℝ) * Fi a b x 0 z := fun z => by
      rw [Fi, Fi, sub_zero, sub_zero, ← smul_sub, eu_smul ht.le, eu_smul ht.le, Real.mul_rpow ht.le (eu_nonneg _), Real.mul_rpow ht.le (eu_nonneg _),
        show (-4 : ℝ) = -b + -a by linarith, Real.rpow_add ht]; ring
    simp only [k2] at k1
    rw [integral_const_mul] at k1
    have k3 : ∫ z, Fi a b (t • x) 0 z = t ^ 3 * (t ^ (-4 : ℝ) * ∫ z, Fi a b x 0 z) := by rw [k1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [k3, ← mul_assoc, ← Real.rpow_natCast t 3, ← Real.rpow_add ht]; norm_num

include ha ha' hb hb' hab in
/-- `|·|^{-b} * |·|^{-a} * Δκ = -c κ`。 -/
theorem riesz_inv {κ : Sm} (h : Cs κ) (y : E3) : Integrable (fun z => eu (y - z) ^ (-b) * (Kc a (lap κ) : E3 → ℝ) z) volume ∧
    ∫ z, eu (y - z) ^ (-b) * (Kc a (lap κ) : E3 → ℝ) z = -(cF a b * cN * (κ : E3 → ℝ) y) := by
  have ha0 : 0 ≤ a := by linarith
  have hκ := lap_cpt h
  set f : E3 × E3 → ℝ := fun q => (lap κ : E3 → ℝ) q.1 * Fi a b y q.1 q.2 with hf
  have hfm : AEStronglyMeasurable f (volume.prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    have m1 : Measurable fun q : E3 × E3 => eu (y - q.2) ^ (-b) := (eu_meas _).comp (measurable_const.sub measurable_snd)
    have m2 : Measurable fun q : E3 × E3 => eu (q.2 - q.1) ^ (-a) := (eu_meas _).comp (measurable_snd.sub measurable_fst)
    exact ((sm_cont (lap κ)).measurable.comp measurable_fst).mul (m1.mul m2)
  have hae : ∀ᵐ w : E3, w ≠ y := by simp [ae_iff, measure_singleton]
  have hN : Integrable (fun w => (lap κ : E3 → ℝ) w * eu (y - w) ^ (-1 : ℝ)) volume := by
    have := (Kc_int hκ (a := 1) (by norm_num) (by norm_num) y).comp_sub_left y
    simp only [sub_sub_cancel] at this
    exact this.congr (ae_of_all _ fun z => mul_comm _ _)
  have hfi : Integrable f (volume.prod volume) := by
    rw [integrable_prod_iff hfm]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae] with w hw
      exact (Fi_int ha ha' hb hb' hab (Ne.symm hw)).const_mul ((lap κ : E3 → ℝ) w)
    · refine ((hN.norm).const_mul (cF a b)).congr ?_
      filter_upwards [hae] with w hw
      show _ = ∫ z, ‖(lap κ : E3 → ℝ) w * Fi a b y w z‖
      have e : ∀ z, ‖(lap κ : E3 → ℝ) w * Fi a b y w z‖ = ‖(lap κ : E3 → ℝ) w‖ * Fi a b y w z := fun z => by
        rw [norm_mul, Real.norm_of_nonneg (Fi_nonneg _ _ _)]
      simp only [e]
      rw [integral_const_mul, riesz_comp hab (Ne.symm hw), norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (eu_nonneg _) _)]; ring
  have e1 : ∀ z, eu (y - z) ^ (-b) * (Kc a (lap κ) : E3 → ℝ) z = ∫ w, f (w, z) := fun z => by
    rw [Kc_apply' hκ ha0 ha', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [hf, Fi]; ring
  simp only [e1]
  refine ⟨hfi.integral_prod_right, ?_⟩
  rw [integral_integral_swap (f := fun z w => f (w, z)) hfi.swap]
  have e2 : ∫ w, ∫ z, f (w, z) = ∫ w, cF a b * ((lap κ : E3 → ℝ) w * eu (y - w) ^ (-1 : ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with w hw
    simp only [hf]
    rw [integral_const_mul, riesz_comp hab (Ne.symm hw)]; ring
  rw [e2, integral_const_mul]
  -- Newton 位势，平移
  set κ' : Sm := ⟨fun z => (κ : E3 → ℝ) (y - z), (sm κ).comp (contDiff_const.sub contDiff_id : ContDiff ℝ ∞ fun z : E3 => y - z)⟩ with hκ'
  have hc' : Cs κ' := h.comp_homeomorph (Homeomorph.subLeft y)
  have e3 : ∀ z, (lap κ' : E3 → ℝ) z = (lap κ : E3 → ℝ) (y - z) := by
    have k1 : ∀ (g : Sm) (g' : Sm) (s : ℝ), (∀ z, (g' : E3 → ℝ) z = s * (g : E3 → ℝ) (y - z)) → ∀ ν z, (pd ν g' : E3 → ℝ) z = (-s) * (pd ν g : E3 → ℝ) (y - z) := by
      intro g g' s hg ν z
      have hd : HasFDerivAt (fun z : E3 => y - z) (-(ContinuousLinearMap.id ℝ E3)) z := (hasFDerivAt_id (𝕜 := ℝ) z).const_sub y
      have h2 := ((sm_diff g (y - z)).hasFDerivAt.comp z hd).const_mul s
      have h3 : (g' : E3 → ℝ) = fun z => s * (g : E3 → ℝ) (y - z) := funext hg
      have h4 : HasFDerivAt (g' : E3 → ℝ) (s • ((fderiv ℝ (g : E3 → ℝ) (y - z)).comp (-(ContinuousLinearMap.id ℝ E3)))) z := by rw [h3]; exact h2
      rw [pd_apply, h4.fderiv, pd_apply]
      simp
    intro z
    rw [lap_apply, lap_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have k2 := k1 κ κ' 1 (fun z => by rw [one_mul]) ν
    have k3 := k1 (pd ν κ) (pd ν κ') (-1) k2 ν z
    rw [k3]; ring
  have e4 : ∫ w, (lap κ : E3 → ℝ) w * eu (y - w) ^ (-1 : ℝ) = ∫ z, eu z ^ (-1 : ℝ) * (lap κ' : E3 → ℝ) z := by
    rw [← integral_sub_left_eq_self (fun w => (lap κ : E3 → ℝ) w * eu (y - w) ^ (-1 : ℝ)) volume y]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [sub_sub_cancel, e3]; ring
  rw [e4, newton hc']
  show cF a b * -(cN * (κ : E3 → ℝ) (y - 0)) = _
  rw [sub_zero]; ring

end comp

end FC

end Flow

end ConformalPhi4
