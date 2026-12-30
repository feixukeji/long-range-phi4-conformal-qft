import ConformalPhi4.BMS.QuadraticInt

/-! 单块差的平均和二阶乘积。矩形上保留有序点对，包括两点落在同一块的情形。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation.Quad
open Flow Flow.FC Tiling Classical QEstimate Moment
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
set_option Elab.async false

variable {σ L : ℕ} {hσ : 2 ≤ σ} {a b : Blk} {K₁ ε : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}

def inc (D : CovarianceData K₁ σ L ε) (j : Wick.Power) (φ : Field σ hσ {a})
    (ζ : Sm) (x : E3) : ℝ :=
  j.poly (D.cov.C 0) (shifted φ ζ x) - j.poly (ctAt L ε D.cov) (fieldValue φ x)

def diff (D : CovarianceData K₁ σ L ε) (j : Wick.Power) (φ : Field σ hσ {a}) (ζ : Sm) :=
  ∫ x in cb a, inc D j φ ζ x

lemma singleton_poly (L : ℕ) (a : Blk) : IsPoly L a.lev {a} :=
  ⟨Step.conn_singleton _ _,by simp⟩

lemma pot_one (g m : ℂ) (c : ℝ) (φ : Field σ hσ {a}) :
    potential Set.univ g m c φ =
    ∫ x in cb a, g * (wick4 c (fieldValue φ x) : ℂ) + m * (wick2 c (fieldValue φ x) : ℂ) := by
  have hu : (univ : Finset (↥({a} : Finset Blk))) = {⟨_,mem_singleton_self a⟩} := by
    ext x; simp [Subtype.ext_iff,mem_singleton.mp x.property]
  simp only [potential,hu,sum_singleton,Set.univ_inter]
  refine setIntegral_congr_fun (cb_meas _) fun x hx => ?_
  rw [inside (singleton_poly 1 a) ⟨_,mem_singleton_self a⟩ hx]

lemma continuous_val (φ : Field σ hσ {a}) :
    ContinuousOn (fieldValue φ) (cb a) :=
  (((fieldHasTraces φ).1 ⟨_,mem_singleton_self a⟩ (zeroIndex 2)).1.mono cb_sub_cube).congr
    (fun _ hx => inside (singleton_poly 1 a) _ hx φ)

lemma poly_int (j : Wick.Power) (c : ℝ) (φ : Field σ hσ {a}) :
    IntegrableOn (fun x => j.poly c (fieldValue φ x)) (cb a) := by
  let i : ↥({a} : Finset Blk) := ⟨_,mem_singleton_self a⟩
  have hi : IntegrableOn (fun x => j.poly c (fieldTrace φ i (zeroIndex 2) x)) (cb a) := by
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact (cube_compact a.pos) ?_)
      cb_sub_cube
    have ht : ContinuousOn (fieldTrace φ i (zeroIndex 2)) (cube a.pos) :=
      ((fieldHasTraces φ).1 i (zeroIndex 2)).1
    cases j <;> simp only [Wick.Power.poly,wick4,wick2] <;> fun_prop
  exact hi.congr_fun (fun _ hx => by rw [inside (singleton_poly 1 a) i hx]) (cb_meas _)

lemma diff_eq (D : CovarianceData K₁ σ L ε) (j : Wick.Power) (φ : Field σ hσ {a}) (ζ : Sm) :
    diff D j φ ζ =
      (∫ x in cb a, j.poly (D.cov.C 0) (fieldValue (restrictSmooth σ hσ {a} ζ + φ) x)) -
      (∫ x in cb a, j.poly (ctAt L ε D.cov) (fieldValue φ x)) := by
  rw [diff,← integral_sub (poly_int ..) (poly_int ..)]
  refine setIntegral_congr_fun (cb_meas _) fun x hx => ?_
  rw [inc,shifted_eq (singleton_poly 1 a) φ ζ (mem_singleton_self a) hx]

lemma diffV_eq (D : CovarianceData K₁ σ L ε) (g m : ℂ) (φ : Field σ hσ {a}) (ζ : Sm) :
    diffV g m (D.cov.C 0) (ctAt L ε D.cov) (restrictSmooth σ hσ {a} ζ) φ =
      g * (diff D .fourth φ ζ : ℂ) + m * (diff D .square φ ζ : ℂ) := by
  have h (c : ℝ) (ψ : Field σ hσ {a}) : potential Set.univ g m c ψ =
      g * ((∫ x in cb a, Wick.Power.fourth.poly c (fieldValue ψ x) : ℝ) : ℂ) +
      m * ((∫ x in cb a, Wick.Power.square.poly c (fieldValue ψ x) : ℝ) : ℂ) := by
    rw [pot_one,← integral_complex_ofReal,← integral_complex_ofReal,← integral_const_mul,
      ← integral_const_mul]
    exact integral_add ((poly_int .fourth c ψ).ofReal.const_mul g)
        ((poly_int .square c ψ).ofReal.const_mul m)
  rw [diffV,h,h,diff_eq,diff_eq]
  push_cast; ring

lemma inc_meas (D : CovarianceData K₁ σ L ε) (j : Wick.Power) (φ : Field σ hσ {a}) :
    Measurable (Function.uncurry (inc D j φ)) := by
  have hv : Measurable fun p : Sm × E3 => fieldValue φ p.2 := (value_meas φ).comp measurable_snd
  have hp (c : ℝ) : Continuous (j.poly c) := by
    change Continuous (fun t => j.poly c t)
    cases j <;> simp only [Wick.Power.poly,wick4,wick2] <;> fun_prop
  exact ((hp _).measurable.comp (joint_meas.add hv)).sub ((hp _).measurable.comp hv)

lemma inc_dom (H : Params M) (j : Wick.Power) (φ : Field σ hσ {a}) :
    ∃ u : Sm → ℝ, Rich M.P u ∧ ∀ ζ x, x ∈ cb a → ‖inc D j φ ζ x‖ ≤ u ζ := by
  have := M.probability
  have hr := radius_rich H (singleton_poly L a).2 φ
  have h (c : ℝ) : ∃ u : Sm → ℝ, Rich M.P u ∧
      ∀ ζ t, |t| ≤ radius φ ζ → ‖j.poly c t‖ ≤ u ζ := by
    cases j with
    | linear => exact ⟨_,hr,fun _ _ ht => ht⟩
    | square =>
      refine ⟨_,(hr.pow 2).add (Rich.const |c|),fun ζ t ht => ?_⟩
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht _
    | fourth =>
      refine ⟨_,((hr.pow 4).add ((Rich.const |6*c|).mul (hr.pow 2))).add
        (Rich.const |3*c^2|),fun ζ t ht => ?_⟩
      simp only [Wick.Power.poly,wick4,Real.norm_eq_abs]
      refine (abs_add_le ..).trans (add_le_add_left ((abs_sub ..).trans ?_) _)
      rw [abs_mul,abs_pow,abs_pow]
      gcongr
  obtain ⟨u,hu,h₁⟩ := h (D.cov.C 0)
  obtain ⟨v,hv,h₂⟩ := h (ctAt L ε D.cov)
  refine ⟨_,hu.add hv,fun ζ x hx => (norm_sub_le ..).trans (add_le_add (h₁ ζ _ ?_) (h₂ ζ _ ?_))⟩
  · rw [← shifted_eq (singleton_poly L a) φ ζ (mem_singleton_self a) hx,
      inside (singleton_poly L a) ⟨_,mem_singleton_self a⟩ hx]
    exact (trace_le_direction _ _ _ (cb_sub_cube hx)).trans (rad φ ζ).2
  · rw [inside (singleton_poly L a) ⟨_,mem_singleton_self a⟩ hx]
    refine (trace_le_direction _ _ _ (cb_sub_cube hx)).trans ?_
    unfold radius
    linarith [apply_nonneg (directionNorm σ hσ {a}) (restrictSmooth σ hσ {a} ζ)]

lemma cb_prob (a : Blk) : IsProbabilityMeasure (volume.restrict (cb a)) :=
  ⟨by simp⟩

lemma inc_int (H : Params M) (j : Wick.Power) (φ : Field σ hσ {a}) :
    Integrable (Function.uncurry (inc D j φ)) (M.P.prod (volume.restrict (cb a))) ∧
    Rich M.P (diff D j φ) := by
  have := M.probability
  have := cb_prob a
  obtain ⟨u,hu,hb⟩ := inc_dom H j φ
  have hm := inc_meas D j φ
  constructor
  · refine (hu.int.comp_fst _).mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cb_meas a))]
      with p hp
    exact hb _ _ hp
  · refine hu.mono (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cb a))).aestronglyMeasurable
      fun ζ => ?_
    refine (norm_integral_le_integral_norm _).trans ?_
    have h : ∀ᵐ x ∂volume.restrict (cb a), ‖inc D j φ ζ x‖ ≤ u ζ :=
      (ae_restrict_mem (cb_meas a)).mono (hb ζ)
    have hi : IntegrableOn (inc D j φ ζ) (cb a) :=
      (integrable_const (u ζ)).mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable h
    exact (integral_mono_ae hi.norm (integrable_const _) h).trans (by simp [le_abs_self])

theorem diff_mean (H : Params M) (j : Wick.Power) (φ : Field σ hσ {a}) :
    (∫ ζ, diff D j φ ζ ∂M.P) = 0 := by
  have := M.probability
  unfold diff
  rw [integral_integral_swap (inc_int H j φ).1]
  refine integral_eq_zero_of_ae ?_
  refine ae_of_all _ fun x => ?_
  obtain ⟨hi,he⟩ := Wick.mean M x j (fieldValue φ x)
  simp only [inc,shifted]
  erw [integral_sub hi (integrable_const _),he]
  simp

def born (D : CovarianceData K₁ σ L ε) (g : ℂ) (f : E3 → ℝ) (z : Pair) : ℂ :=
  let u := f z.1
  let v := f z.2
  let c := ctAt L ε D.cov
  let r := D.cov.C (delta z)
  let s := remain D (delta z)
  g^2 * ((created u v c r s + (localPart u c r s + localPart v c r s)/2 : ℝ) : ℂ)

def rect (a b : Blk) := cb a ×ˢ cb b

theorem pair_mean (H : Params M) (g : ℂ) (φ : Field σ hσ {a}) (ψ : Field σ hσ {b})
    (f : E3 → ℝ) (ha : Set.EqOn (fieldValue φ) f (cb a)) (hb : Set.EqOn (fieldValue ψ) f (cb b)) :
    IntegrableOn (born D g f) (rect a b) ∧
    g^2 * ((∫ ζ, diff D .fourth φ ζ * diff D .fourth ψ ζ / 2 ∂M.P : ℝ) : ℂ) =
      ∫ z in rect a b, born D g f z := by
  have := M.probability
  have := cb_prob a
  have := cb_prob b
  let A := inc D .fourth φ
  let B := inc D .fourth ψ
  let F := fun (ζ : Sm) (z : Pair) => A ζ z.1 * B ζ z.2 / 2
  let μ := (volume.restrict (cb a)).prod (volume.restrict (cb b))
  have hm : Measurable (Function.uncurry F) :=
    (((inc_meas D .fourth φ).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((inc_meas D .fourth ψ).comp (measurable_fst.prodMk measurable_snd.snd))).div_const _
  obtain ⟨u,hu,hu'⟩ := inc_dom H .fourth φ
  obtain ⟨v,hv,hv'⟩ := inc_dom H .fourth ψ
  have hi : Integrable (Function.uncurry F) (M.P.prod μ) := by
    refine (((hu.mul hv).int.div_const 2).comp_fst μ).mono' hm.aestronglyMeasurable ?_
    have h : ∀ᵐ z ∂μ, z ∈ rect a b := by
      unfold μ rect; rw [Measure.prod_restrict,← Measure.volume_eq_prod]
      exact ae_restrict_mem ((cb_meas _).prod (cb_meas _))
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with p hp
    simp only [Function.uncurry,F,norm_div,norm_mul,Real.norm_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul (hu' _ _ hp.1) (hv' _ _ hp.2)
      (norm_nonneg _) ((norm_nonneg _).trans (hu' _ _ hp.1))) (by norm_num)
  have h (ζ) : diff D .fourth φ ζ * diff D .fourth ψ ζ / 2 = ∫ z, F ζ z ∂μ := by
    unfold F μ; rw [integral_div,integral_prod_mul]; rfl
  have he (z : Pair) (hz : z ∈ rect a b) :
      g^2 * ((∫ ζ, F ζ z ∂M.P : ℝ) : ℂ) = born D g f z := by
    simp only [F,A,B,inc,Wick.Power.poly,shifted,ha hz.1,hb hz.2]
    exact congrArg (fun v : ℝ => g^2 * (v:ℂ))
      (pair_law M z.1 z.2 (f z.1) (f z.2)).centered.eq
  constructor
  · have hh := hi.integral_prod_right.ofReal.const_mul (g^2)
    unfold μ at hh
    rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hh
    exact hh.congr ((ae_restrict_mem ((cb_meas a).prod (cb_meas b))).mono he)
  simp_rw [h]
  rw [integral_integral_swap hi,← integral_complex_ofReal,← integral_const_mul]
  unfold μ rect
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  exact setIntegral_congr_fun ((cb_meas _).prod (cb_meas _)) he

end
end ConformalPhi4.BMS.Order.Interpolation.Quad
