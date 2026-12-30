/-
核 `nk(x) = ∏_k |x_k|^{-11/12} 1_{|x_k| < 1}`：在 `ℝ³` 上可积，控制 `|x|^{-11/4} 1_{|x| < 1}`。
`Q` 的二重积分中，核 `w^{(2)}`、`w^{(3)}` 本身不可积，乘上由差商给出的 `|x - y|²` 之后受它控制。
-/
import ConformalPhi4.FieldSp
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling

/-- 一维的核。 -/
noncomputable def k1 (t : ℝ) : ℝ := (Set.Ioo (-1 : ℝ) 1).indicator (fun t => |t| ^ (-(11 / 12) : ℝ)) t

lemma k1_nonneg (t : ℝ) : 0 ≤ k1 t := Set.indicator_nonneg (fun _ _ => by positivity) t

lemma k1_meas : Measurable k1 :=
  Measurable.indicator (by fun_prop) measurableSet_Ioo

lemma k1_int : Integrable k1 := by
  rw [show k1 = (Set.Ioo (-1 : ℝ) 1).indicator (fun t => |t| ^ (-(11 / 12) : ℝ)) from rfl,
    integrable_indicator_iff measurableSet_Ioo]
  have h1 : IntervalIntegrable (fun t : ℝ => |t| ^ (-(11 / 12) : ℝ)) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(11 / 12)) (by norm_num)).congr ?_
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    simp only [abs_of_pos ht.1]
  have h2 : IntervalIntegrable (fun t : ℝ => |t| ^ (-(11 / 12) : ℝ)) volume (-1) 0 := by
    have h3 := (IntervalIntegrable.iff_comp_neg).1 h1.symm
    simpa using h3
  have h4 := h2.trans h1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h4
  exact h4

/-- 三维的核。 -/
noncomputable def nk (x : E3) : ℝ := ∏ k, k1 (x k)

lemma nk_nonneg (x : E3) : 0 ≤ nk x := prod_nonneg fun _ _ => k1_nonneg _

lemma nk_meas : Measurable nk := Finset.measurable_prod _ fun k _ => k1_meas.comp (measurable_pi_apply k)

lemma nk_int : Integrable nk := by
  have := Integrable.fintype_prod (𝕜 := ℝ) (ι := Fin 3) (f := fun _ => k1) (μ := fun _ => (volume : Measure ℝ))
    fun _ => k1_int
  exact this

/-- 核的积分。 -/
noncomputable def Nk : ℝ := ∫ x, nk x

lemma Nk_nonneg : 0 ≤ Nk := integral_nonneg nk_nonneg

lemma nk_zero {x : E3} (h : 1 ≤ ‖x‖) : nk x = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, 1 ≤ |x k| := by
    by_contra h1
    push Not at h1
    have := (pi_norm_lt_iff one_pos).2 fun k => by rw [Real.norm_eq_abs]; exact h1 k
    linarith
  refine prod_eq_zero (mem_univ k) (Set.indicator_of_notMem (fun h1 => ?_) _)
  have := abs_lt.2 h1; linarith

/-- 核控制 `|x|^{-s}`，`s ≤ 11/4`。 -/
lemma le_nk {x : E3} (h0 : ∀ k, x k ≠ 0) (h1 : ‖x‖ < 1) {s : ℝ} (hs : s ≤ 11 / 4) : ‖x‖ ^ (-s) ≤ nk x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 fun h => h0 0 (by rw [h]; rfl)
  have h2 : ‖x‖ ^ (-s) ≤ ‖x‖ ^ (-(11 / 4) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos h1.le (by linarith)
  refine h2.trans ?_
  have h3 : ‖x‖ ^ (-(11 / 4) : ℝ) = ∏ _k : Fin 3, ‖x‖ ^ (-(11 / 12) : ℝ) := by
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  rw [h3, nk]
  refine prod_le_prod (fun _ _ => by positivity) fun k _ => ?_
  have h4 : |x k| ≤ ‖x‖ := by have := norm_le_pi_norm x k; rwa [Real.norm_eq_abs] at this
  have h5 : x k ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.1 (h4.trans_lt h1)
  rw [k1, Set.indicator_of_mem h5]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.2 (h0 k)) h4 (by norm_num)

/-- 几乎处处，两点的各坐标都不同。 -/
lemma ae_ne : ∀ᵐ r : E3 × E3, ∀ k, (r.1 - r.2) k ≠ 0 := by
  rw [ae_all_iff]
  intro k
  let f : (E3 × E3) →ₗ[ℝ] ℝ := (LinearMap.proj k).comp (LinearMap.fst ℝ E3 E3 - LinearMap.snd ℝ E3 E3)
  have h1 : (volume.prod volume : Measure (E3 × E3)) (LinearMap.ker f : Set (E3 × E3)) = 0 := by
    haveI : (volume.prod volume : Measure (E3 × E3)).IsAddHaarMeasure :=
      MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
    refine Measure.addHaar_submodule _ _ fun h => ?_
    have h2 : ((fun _ => 1, 0) : E3 × E3) ∈ LinearMap.ker f := by rw [h]; exact Submodule.mem_top
    have h3 : f ((fun _ => 1, 0) : E3 × E3) = 1 := by simp [f]
    rw [LinearMap.mem_ker, h3] at h2
    exact one_ne_zero h2
  rw [ae_iff]
  refine measure_mono_null (fun r hr => ?_) h1
  simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hr
  exact hr

/-- 块集的积分区域：两点所在的块恰好组成 `X`。 -/
def tX (X : Finset Blk) : Set (E3 × E3) :=
  {r | ∃ a ∈ X, ∃ b ∈ X, r.1 ∈ cb a ∧ r.2 ∈ cb b ∧ ∀ x ∈ X, x = a ∨ x = b}

lemma tX_eq (X : Finset Blk) : tX X =
    ⋃ a ∈ X, ⋃ b ∈ X, ⋃ (_ : ∀ x ∈ X, x = a ∨ x = b), cb a ×ˢ cb b := by
  ext r
  simp only [tX, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop]
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2, h3⟩; exact ⟨a, ha, b, hb, h3, h1, h2⟩
  · rintro ⟨a, ha, b, hb, h3, h1, h2⟩; exact ⟨a, ha, b, hb, h1, h2, h3⟩

lemma tX_meas (X : Finset Blk) : MeasurableSet (tX X) := by
  rw [tX_eq]
  refine Finset.measurableSet_biUnion _ fun a _ => Finset.measurableSet_biUnion _ fun b _ => ?_
  exact MeasurableSet.iUnion fun _ => (cb_meas a).prod (cb_meas b)

/-- 至少三个块时区域为空。 -/
lemma tX_empty {X : Finset Blk} (h : 3 ≤ X.card) : tX X = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun r hr => ?_
  obtain ⟨a, _, b, _, _, _, h3⟩ := hr
  classical
  have h4 : X ⊆ {a, b} := fun x hx => by simpa using h3 x hx
  have := (card_le_card h4).trans card_le_two
  omega

/-- 块集之并。 -/
def cbU (X : Finset Blk) : Set E3 := ⋃ x ∈ X, cb x

lemma cbU_meas (X : Finset Blk) : MeasurableSet (cbU X) := Finset.measurableSet_biUnion _ fun x _ => cb_meas x

lemma cbU_vol (X : Finset Blk) : (volume : Measure E3) (cbU X) ≤ X.card := by
  refine (measure_biUnion_finset_le X cb).trans (le_of_eq ?_)
  simp [cb_vol]

lemma kern_int0 (X : Finset Blk) : Integrable (fun r : E3 × E3 => (cbU X).indicator (fun _ => (1 : ℝ)) r.2 * nk (r.1 - r.2))
    (volume.prod volume) := by
  have hf : Integrable ((cbU X).indicator fun _ => (1 : ℝ)) (volume : Measure E3) :=
    (integrable_indicator_iff (cbU_meas X)).2 (integrableOn_const ((cbU_vol X).trans_lt (by simp)).ne)
  exact Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf nk_int

lemma kern_val (X : Finset Blk) : ∫ r : E3 × E3, (cbU X).indicator (fun _ => (1 : ℝ)) r.2 * nk (r.1 - r.2)
    ∂(volume.prod volume) ≤ X.card * Nk := by
  have hf : Integrable ((cbU X).indicator fun _ => (1 : ℝ)) (volume : Measure E3) :=
    (integrable_indicator_iff (cbU_meas X)).2 (integrableOn_const ((cbU_vol X).trans_lt (by simp)).ne)
  rw [integral_prod _ (kern_int0 X)]
  have h1 := integral_convolution (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
    (ContinuousLinearMap.mul ℝ ℝ) hf nk_int
  have h2 : ∫ x : E3, ∫ y : E3, (cbU X).indicator (fun _ => (1 : ℝ)) y * nk (x - y) =
      (∫ y, (cbU X).indicator (fun _ => (1 : ℝ)) y) * ∫ x, nk x := h1
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ Nk_nonneg
  rw [integral_indicator (cbU_meas X), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have := ENNReal.toReal_mono (by simp) (cbU_vol X)
  simpa using this

lemma kern_le (X : Finset Blk) (r : E3 × E3) (hr : r ∈ tX X) :
    (cbU X).indicator (fun _ => (1 : ℝ)) r.2 * nk (r.1 - r.2) = nk (r.1 - r.2) := by
  obtain ⟨a, _, b, hb, _, h2, _⟩ := hr
  have h4 : r.2 ∈ cbU X := Set.mem_biUnion hb h2
  rw [Set.indicator_of_mem h4, one_mul]

/-- 核在积分区域上可积。 -/
lemma kern_int (X : Finset Blk) : Integrable (fun r : E3 × E3 => nk (r.1 - r.2)) (volume.restrict (tX X)) := by
  refine ((kern_int0 X).mono_measure (μ := volume.restrict (tX X)) Measure.restrict_le_self).congr ?_
  exact (ae_restrict_iff' (tX_meas X)).2 (Eventually.of_forall fun r hr => kern_le X r hr)

lemma kern_bd (X : Finset Blk) : ∫ r in tX X, nk (r.1 - r.2) ≤ X.card * Nk := by
  refine le_trans ?_ (kern_val X)
  have h1 : ∫ r in tX X, nk (r.1 - r.2) = ∫ r in tX X, (cbU X).indicator (fun _ => (1 : ℝ)) r.2 * nk (r.1 - r.2) :=
    setIntegral_congr_fun (tX_meas X) fun r hr => (kern_le X r hr).symm
  rw [h1]
  exact setIntegral_le_integral (kern_int0 X) (Eventually.of_forall fun r =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (nk_nonneg _))

end Flow

end ConformalPhi4
