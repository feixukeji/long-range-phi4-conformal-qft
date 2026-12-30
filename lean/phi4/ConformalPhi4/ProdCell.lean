/-
标准的高斯胞腔：`ℝ^ι` 上独立的标准正态坐标，`ι` 可数；平移的方向是有限支的序列。
实现 `Reveal.GCell`。
-/
import ConformalPhi4.CellIneq
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

variable {ι : Type*}

/-- 独立的标准正态坐标。 -/
noncomputable def stdγ (ι : Type*) : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι => gaussianReal 0 1

instance : IsProbabilityMeasure (stdγ ι) := by unfold stdγ; infer_instance

/-- 有限支的序列。 -/
structure FS (ι : Type*) where
  c : ι → ℝ
  s : Finset ι
  supp : ∀ i, i ∉ s → c i = 0

noncomputable instance : Norm (FS ι) := ⟨fun g => √(∑ i ∈ g.s, g.c i ^ 2)⟩

lemma FS.norm_sq (g : FS ι) : ‖g‖ ^ 2 = ∑ i ∈ g.s, g.c i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- 有限个坐标的函数之积。 -/
lemma lint_prod (s : Finset ι) {h : ι → ℝ → ℝ≥0∞} (hm : ∀ i, Measurable (h i)) :
    ∫⁻ x, ∏ i ∈ s, h i (x i) ∂(stdγ ι) = ∏ i ∈ s, ∫⁻ x, h i x ∂(gaussianReal 0 1) := by
  have h1 : iIndepFun (fun (i : ι) (x : ι → ℝ) => h i (x i)) (stdγ ι) :=
    iIndepFun_infinitePi (X := fun i => h i) (P := fun _ => gaussianReal 0 1) hm
  have h2 := lintegral_prod_eq_prod_lintegral_of_indepFun s _ h1 fun i => (hm i).comp (measurable_pi_apply i)
  refine h2.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ι => gaussianReal 0 1) i).lintegral_comp (hm i)

/-! ### 旋转不变 -/

lemma rot1 {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => a * p.1 + b * p.2) = gaussianReal 0 1 := by
  have h1 : IndepFun (fun p : ℝ × ℝ => a * p.1) (fun p : ℝ × ℝ => b * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    indepFun_prod (X := fun x => a * x) (Y := fun x => b * x) (by fun_prop) (by fun_prop)
  have e1 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => a * p.1) =
      gaussianReal (a * 0) (NNReal.mk (a ^ 2) (sq_nonneg _) * 1) := by
    rw [← gaussianReal_map_const_mul, show (fun p : ℝ × ℝ => a * p.1) = (fun x => a * x) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_fst_prod]
    simp
  have e2 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => b * p.2) =
      gaussianReal (b * 0) (NNReal.mk (b ^ 2) (sq_nonneg _) * 1) := by
    rw [← gaussianReal_map_const_mul, show (fun p : ℝ × ℝ => b * p.2) = (fun x => b * x) ∘ Prod.snd from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_snd_prod]
    simp
  have h2 := h1.map_add_eq_map_conv_map (by fun_prop) (by fun_prop)
  rw [e1, e2, gaussianReal_conv_gaussianReal] at h2
  have h3 : ((fun p : ℝ × ℝ => a * p.1) + fun p : ℝ × ℝ => b * p.2) = fun p => a * p.1 + b * p.2 := rfl
  rw [h3] at h2
  rw [h2]
  congr 1
  · ring
  · ext; push_cast; simpa using hab

theorem rot_std {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((stdγ ι).prod (stdγ ι)).map (fun p : (ι → ℝ) × (ι → ℝ) => a • p.1 + b • p.2) = stdγ ι := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hr : Measurable fun p : (ι → ℝ) × (ι → ℝ) => a • p.1 + b • p.2 :=
    (measurable_fst.const_smul a).add (measurable_snd.const_smul b)
  rw [Measure.map_apply hr (.pi s.countable_toSet fun _ _ => ht _)]
  -- 限制到有限个坐标
  have k1 : ((stdγ ι).prod (stdγ ι)).map (Prod.map s.restrict s.restrict) =
      (Measure.pi fun _ : s => gaussianReal 0 1).prod (Measure.pi fun _ : s => gaussianReal 0 1) := by
    rw [← Measure.map_prod_map _ _ (Finset.measurable_restrict _) (Finset.measurable_restrict _)]
    unfold stdγ; rw [Measure.infinitePi_map_restrict]
  set T : Set ((s → ℝ) × (s → ℝ)) := {q | ∀ i : s, a * q.1 i + b * q.2 i ∈ t i} with hT
  have hTm : MeasurableSet T := by
    have : T = ⋂ i : s, (fun q : (s → ℝ) × (s → ℝ) => a * q.1 i + b * q.2 i) ⁻¹' t i := by ext q; simp [hT]
    rw [this]
    refine MeasurableSet.iInter fun i => measurableSet_preimage ?_ (ht i)
    fun_prop
  have k2 : (fun p : (ι → ℝ) × (ι → ℝ) => a • p.1 + b • p.2) ⁻¹' (Set.pi s t) = Prod.map s.restrict s.restrict ⁻¹' T := by
    ext p; simp [hT, Set.mem_pi]
  rw [k2, ← Measure.map_apply (by fun_prop) hTm, k1]
  -- 换成逐个坐标的积
  have k3 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ s (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  rw [← k3.map_eq, Measure.map_apply k3.measurable hTm]
  have k4 : (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ s) ⁻¹' T =
      Set.pi univ fun i : s => (fun q : ℝ × ℝ => a * q.1 + b * q.2) ⁻¹' t i := by
    ext q; simp [hT, Set.mem_pi, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [k4, Measure.pi_pi]
  rw [← Finset.prod_coe_sort s (fun i => gaussianReal 0 1 (t i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (by fun_prop) (ht i), rot1 hab]

/-! ### 平移 -/

/-- `⟨g, ξ⟩`。 -/
noncomputable def FS.lin (g : FS ι) (x : ι → ℝ) : ℝ := ∑ i ∈ g.s, g.c i * x i

lemma FS.lin_meas (g : FS ι) : Measurable g.lin := by unfold FS.lin; fun_prop

lemma dens1 (c : ℝ) {t : Set ℝ} (ht : MeasurableSet t) :
    ∫⁻ x, t.indicator 1 x * ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2)) ∂(gaussianReal 0 1) = gaussianReal c 1 t := by
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2)) := by fun_prop
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ ht,
    show ∫⁻ x, t.indicator 1 x * ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2)) ∂(volume.withDensity (gaussianPDF 0 1)) =
      ∫⁻ x, gaussianPDF 0 1 x * (t.indicator 1 x * ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2))) from
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) ((measurable_one.indicator ht).mul hm),
    ← lintegral_indicator ht]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ t
  · simp only [Pi.mul_apply, indicator_of_mem hx, Pi.one_apply, one_mul, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  · simp [indicator_of_notMem hx]

/-- 指数密度写成乘积。 -/
lemma FS.exp_prod (g : FS ι) (S : Finset ι) (hS : g.s ⊆ S) (x : ι → ℝ) :
    ENNReal.ofReal (Real.exp (g.lin x - ‖g‖ ^ 2 / 2)) =
      ∏ i ∈ S, ENNReal.ofReal (Real.exp (g.c i * x i - g.c i ^ 2 / 2)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, FS.norm_sq, FS.lin,
    Finset.sum_sub_distrib, ← Finset.sum_div]
  congr 3
  · exact Finset.sum_subset hS fun i _ hi => by rw [g.supp i hi, zero_mul]
  · congr 1; exact Finset.sum_subset hS fun i _ hi => by rw [g.supp i hi]; ring

theorem cm_std (g : FS ι) (F : (ι → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (x + g.c) ∂(stdγ ι) = ∫⁻ x, F x * ENNReal.ofReal (Real.exp (g.lin x - ‖g‖ ^ 2 / 2)) ∂(stdγ ι) := by
  classical
  have hgm := g.lin_meas
  have hd : Measurable fun x => ENNReal.ofReal (Real.exp (g.lin x - ‖g‖ ^ 2 / 2)) := by fun_prop
  have h1 : (stdγ ι).map (fun x => x + g.c) = Measure.infinitePi fun i => gaussianReal (g.c i) 1 := by
    have := Measure.infinitePi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun i x => x + g.c i) fun i => by fun_prop
    refine Eq.trans this ?_
    congr 1; funext i
    rw [gaussianReal_map_add_const, zero_add]
  have h2 : (stdγ ι).withDensity (fun x => ENNReal.ofReal (Real.exp (g.lin x - ‖g‖ ^ 2 / 2))) =
      Measure.infinitePi fun i => gaussianReal (g.c i) 1 := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have hms : MeasurableSet (Set.pi (s : Set ι) t) := .pi s.countable_toSet fun _ _ => ht _
    set S := s ∪ g.s with hS
    set t' : ι → Set ℝ := fun i => if i ∈ s then t i else univ with ht'
    have hmt : ∀ i, MeasurableSet (t' i) := fun i => by simp only [ht']; split_ifs; exacts [ht i, .univ]
    rw [withDensity_apply _ hms, ← lintegral_indicator hms]
    have e1 : ∀ x : ι → ℝ, (Set.pi (s : Set ι) t).indicator (fun x => ENNReal.ofReal (Real.exp (g.lin x - ‖g‖ ^ 2 / 2))) x =
        ∏ i ∈ S, (t' i).indicator 1 (x i) * ENNReal.ofReal (Real.exp (g.c i * x i - g.c i ^ 2 / 2)) := fun x => by
      rw [Finset.prod_mul_distrib, ← g.exp_prod S Finset.subset_union_right x]
      by_cases hx : x ∈ Set.pi (s : Set ι) t
      · rw [indicator_of_mem hx, Finset.prod_eq_one, one_mul]
        intro i _
        refine indicator_of_mem ?_ _
        simp only [ht']; split_ifs with h; exacts [hx i h, trivial]
      · rw [indicator_of_notMem hx]
        simp only [Set.mem_pi, not_forall] at hx
        obtain ⟨i, hi, hxi⟩ := hx
        rw [Finset.prod_eq_zero (i := i) (Finset.mem_union_left _ hi), zero_mul]
        refine indicator_of_notMem ?_ _
        simp only [ht']; rw [if_pos (Finset.mem_coe.1 hi)]; exact hxi
    simp only [e1]
    rw [lint_prod S (h := fun i y => (t' i).indicator 1 y * ENNReal.ofReal (Real.exp (g.c i * y - g.c i ^ 2 / 2)))
      fun i => (measurable_one.indicator (hmt i)).mul (by fun_prop)]
    simp only [dens1 _ (hmt _)]
    rw [← Finset.prod_subset (Finset.subset_union_left : s ⊆ S)]
    · exact Finset.prod_congr rfl fun i hi => by simp only [ht', if_pos hi]
    · intro i _ hi; simp only [ht', if_neg hi, measure_univ]
  rw [← lintegral_map hF (by fun_prop : Measurable fun x : ι → ℝ => x + g.c), h1, ← h2,
    lintegral_withDensity_eq_lintegral_mul _ hd hF]
  exact lintegral_congr fun x => mul_comm _ _

lemma FS.lin_add (g : FS ι) (x : ι → ℝ) : g.lin (x + g.c) = g.lin x + ‖g‖ ^ 2 := by
  rw [FS.norm_sq, FS.lin, FS.lin, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

/-- 数乘。 -/
def FS.smul (t : ℝ) (g : FS ι) : FS ι := ⟨fun i => t * g.c i, g.s, fun i hi => by rw [g.supp i hi, mul_zero]⟩

theorem gau_std (g : FS ι) (t : ℝ) : Integrable (fun x => Real.exp (t * g.lin x)) (stdγ ι) ∧
    ∫ x, Real.exp (t * g.lin x) ∂(stdγ ι) = Real.exp (t ^ 2 * ‖g‖ ^ 2 / 2) := by
  have hgm := g.lin_meas
  have h1 := cm_std (FS.smul t g) (fun _ => 1) measurable_const
  have e1 : ∀ x, (FS.smul t g).lin x = t * g.lin x := fun x => by
    simp only [FS.lin, FS.smul, Finset.mul_sum, mul_assoc]
  have e2 : ‖FS.smul t g‖ ^ 2 = t ^ 2 * ‖g‖ ^ 2 := by
    rw [FS.norm_sq, FS.norm_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [FS.smul]; ring
  simp only [e1, e2, one_mul, lintegral_const, measure_univ, mul_one] at h1
  have h2 : ∫⁻ x, ENNReal.ofReal (Real.exp (t * g.lin x)) ∂(stdγ ι) = ENNReal.ofReal (Real.exp (t ^ 2 * ‖g‖ ^ 2 / 2)) := by
    have e3 : ∀ x, ENNReal.ofReal (Real.exp (t * g.lin x)) =
        ENNReal.ofReal (Real.exp (t * g.lin x - t ^ 2 * ‖g‖ ^ 2 / 2)) * ENNReal.ofReal (Real.exp (t ^ 2 * ‖g‖ ^ 2 / 2)) := fun x => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    simp only [e3]
    rw [lintegral_mul_const _ (by fun_prop), ← h1, one_mul]
  have hI : Integrable (fun x => Real.exp (t * g.lin x)) (stdγ ι) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le), h2]; exact ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), h2,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma coord_int (i : ι) : Integrable (fun x : ι → ℝ => x i) (stdγ ι) ∧ ∫ x : ι → ℝ, x i ∂(stdγ ι) = 0 := by
  have h1 := measurePreserving_eval_infinitePi (fun _ : ι => gaussianReal 0 1) i
  have h2 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  refine ⟨h1.integrable_comp_of_integrable h2, ?_⟩
  have := mp_int h1 (F := fun x : ℝ => x) measurable_id
  refine Eq.trans this ?_
  exact integral_id_gaussianReal

theorem mean_std (g : FS ι) : Integrable g.lin (stdγ ι) ∧ ∫ x, g.lin x ∂(stdγ ι) = 0 := by
  have h1 : ∀ i ∈ g.s, Integrable (fun x : ι → ℝ => g.c i * x i) (stdγ ι) := fun i _ => (coord_int i).1.const_mul _
  refine ⟨integrable_finsetSum _ h1, ?_⟩
  unfold FS.lin
  rw [integral_finsetSum _ h1]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (coord_int i).2, mul_zero]

/-- **标准的高斯胞腔。** -/
noncomputable def stdCell (ι : Type*) : GCell (ι → ℝ) (FS ι) where
  γ := stdγ ι
  prob := inferInstance
  emb g := g.c
  lin g := g.lin
  lin_meas g := g.lin_meas
  rot _ _ h := rot_std h
  cm g F hF := cm_std g F hF
  lin_add g := ae_of_all _ g.lin_add
  gau := gau_std
  mean := mean_std

end Reveal

end ConformalPhi4
