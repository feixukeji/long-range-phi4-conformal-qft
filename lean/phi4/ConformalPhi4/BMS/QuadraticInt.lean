import ConformalPhi4.BMS.QuadraticMoment
import ConformalPhi4.BMS.AnalyticInput
import ConformalPhi4.BMS.Regularity

/-! 固定外场的高斯可积性。保留所有有限次矩，以便逐项积分任意有限乘积。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option Elab.async false

structure Rich {E : Type} [NormedField E] (μ : Measure Sm) (f : Sm → E) : Prop where
  meas : AEStronglyMeasurable f μ
  moment : ∀ n : ℕ, Integrable (fun ζ => ‖f ζ‖^n) μ

namespace Rich
variable {E F : Type} [NormedField E] [NormedField F] {μ : Measure Sm} {f g : Sm → E}

lemma int (h : Rich μ f) : Integrable f μ :=
  (integrable_norm_iff h.meas).mp (by simpa using h.moment 1)

lemma mono {u : Sm → F} (h : Rich μ f) (hm : AEStronglyMeasurable u μ)
    (hb : ∀ ζ, ‖u ζ‖ ≤ ‖f ζ‖) : Rich μ u := by
  refine ⟨hm,fun n => (h.moment n).mono' (hm.norm.pow n) (ae_of_all _ fun ζ => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _

lemma const [IsFiniteMeasure μ] (x : E) : Rich μ (fun _ => x) :=
  ⟨aestronglyMeasurable_const,fun _ => integrable_const _⟩

lemma add (hf : Rich μ f) (hg : Rich μ g) : Rich μ (fun ζ => f ζ + g ζ) := by
  have h := hf.meas.add hg.meas
  refine ⟨h,fun n => (((hf.moment n).add (hg.moment n)).const_mul (2^(n-1))).mono'
    (h.norm.pow n) (ae_of_all _ fun ζ => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) n).trans
    (add_pow_le (norm_nonneg _) (norm_nonneg _) n)

lemma neg (hf : Rich μ f) : Rich μ (fun ζ => -f ζ) :=
  hf.mono hf.meas.neg (by simp)
lemma sub (hf : Rich μ f) (hg : Rich μ g) : Rich μ (fun ζ => f ζ - g ζ) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : Rich μ f) (hg : Rich μ g) : Rich μ (fun ζ => f ζ * g ζ) := by
  have h := hf.meas.mul hg.meas
  refine ⟨h,fun n => ((hf.moment (n*2)).add (hg.moment (n*2))).mono'
    (h.norm.pow n) (ae_of_all _ fun ζ => ?_)⟩
  simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),norm_mul,mul_pow,pow_mul,Pi.add_apply]
  nlinarith [sq_nonneg (‖f ζ‖^n - ‖g ζ‖^n)]

lemma pow (hf : Rich μ f) (k : ℕ) : Rich μ (fun ζ => f ζ ^ k) := by
  refine ⟨hf.meas.pow k,fun n => ?_⟩
  simpa only [norm_pow,pow_mul] using hf.moment (k*n)

lemma prod {ι : Type} [IsFiniteMeasure μ] (s : Finset ι) {F : ι → Sm → E}
    (h : ∀ i ∈ s, Rich μ (F i)) : Rich μ (fun ζ => ∏ i ∈ s, F i ζ) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))
end Rich

namespace Quad
open QEstimate GaussianSquare Moment
variable {σ L i : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {K₁ ε : ℝ}
  {D : CovarianceData K₁ σ L ε} {l : Blk}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

structure Params (M : FluctuationLaw D) : Prop where
  hs : 4 ≤ σ
  ho : Odd L
  hl : 1 ≤ L
  hk : 0 < K₁
  he : ε ∈ Set.Ioc (0:ℝ) (1/5)

variable {M : FluctuationLaw D}

local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

lemma size_rich (H : Params M) (hx : ∀ x ∈ X, x.lev = i) :
    Rich M.P (fun ζ => q (restrictSmooth σ hσ X ζ)) := by
  let κ := budget K₁ σ
  have hk := budget_pos H.hk σ
  let α := fluctuationStrength L ε (3*κ)
  have hl := H.hl
  have ha : 0 < α := mul_pos (by unfold κ; positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have ha' : α ≤ 3*κ := (fluctuation_strength_bounds hl ⟨H.he.1,by linarith [H.he.2]⟩
    ⟨by unfold κ; positivity,le_rfl⟩).2
  have hi := (energy_moment (hσ := hσ) M hx hl H.he.1 H.hk hk le_rfl).1
  have hm : Continuous q := by
    obtain ⟨a,ha,hb⟩ := trace_bound_uniform (hσ := hσ) (X := X) H.hs
    apply Seminorm.continuous_of_continuousAt_zero
    rw [ContinuousAt,map_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun v : V => a*‖v‖) tendsto_const_nhds
      (by simpa using (show Continuous (fun v : V => a*‖v‖) by fun_prop).tendsto 0)
      (fun _ => apply_nonneg ..) hb
  let (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  have h := (hm.measurable.comp (restrictSmooth_measurable σ hσ X)).aestronglyMeasurable (μ := M.P)
  refine ⟨h,fun n => ?_⟩
  obtain ⟨C,_,hc⟩ := pointwise_fluctuation_bound n σ H.hs
  refine (hi.const_mul (C * α ^ (-(n:ℝ)/2))).mono' (h.norm.pow n) (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (apply_nonneg ..)]
  exact hc ha ha' _ n le_rfl

def radius (φ : V) (ζ : Sm) := 1 + q φ + q (restrictSmooth σ hσ X ζ)

lemma radius_rich (H : Params M) (hx : ∀ x ∈ X, x.lev = i) (φ : V) :
    Rich M.P (radius φ) := by
  have := M.probability
  exact (Rich.const _).add (size_rich H hx)

lemma rad (φ : V) (ζ : Sm) :
    1 ≤ radius φ ζ ∧ q (restrictSmooth σ hσ X ζ + φ) ≤ radius φ ζ := by
  unfold radius
  constructor
  · linarith [apply_nonneg q φ,apply_nonneg q (restrictSmooth σ hσ X ζ)]
  · exact (map_add_le_add ..).trans (by linarith)

lemma value_meas (φ : V) : Measurable (fieldValue φ) := by
  refine Finset.measurable_fun_sum _ fun x _ => ?_
  have h := (((fieldHasTraces φ).1 x (zeroIndex 2)).1.mono cb_sub_cube).measurable_piecewise
    (continuous_zero (X := E3) (M := ℝ)).continuousOn (cb_meas x.val)
  convert h using 1
  funext y; simp [Set.indicator,Set.piecewise]

def density (g : ℂ) (w : WeightedKernels) (C : E3 → ℝ) (f : E3 → ℝ) (z : Pair) :=
  let r := WithLp.toLp 2 (delta z)
  g^2 * (8*w.rep 0 r*(W33 (f z.1) (f z.2) (C 0) (C (delta z)):ℂ) -
    18*w.rep 1 r*(W22 (f z.1) (f z.2) (C 0) (C (delta z)):ℂ) -
    24*w.rep 2 r*(W11 (f z.1) (f z.2) (C 0) (C (delta z)):ℂ))

lemma q_eq (hp : IsPoly L i X) (g : ℂ) (w : WeightedKernels) (C : E3 → ℝ) (φ : V) :
    localQ L i g C w φ = ∫ z in tX X, density g w C (fieldValue φ) z := by
  rw [localQ,if_pos hp,← integral_const_mul]; rfl

lemma density_ae (g : ℂ) (w : WeightedKernels) (C : Sm) (φ : V) :
    density g w C (fieldValue φ) =ᵐ[volume] fun z => weight g z * wick C w φ z := by
  filter_upwards [ae_ne] with z hz
  let y := delta z
  have h₀ : ∀ j, y j ≠ 0 := hz
  have ht : 0 < ‖y‖ := norm_pos_iff.mpr fun e => h₀ 0 (by rw [e]; rfl)
  simp only [density]
  by_cases hr : euclideanLength (delta z) < 1
  · have hn : (nk (delta z) : ℂ) ≠ 0 := by
      exact_mod_cast (nk_pos h₀ ((norm_le_euc y).trans_lt hr)).ne'
    have hm : z ∈ {z | euclideanLength (delta z) ≤ 1} := hr.le
    obtain ⟨h₃,h₂,h₁⟩ := cancellations (fieldValue φ z.1) (fieldValue φ z.2)
      ((C:E3 → ℝ) 0) ((C:E3 → ℝ) (delta z)) ht
    rw [h₃,h₂,h₁]
    simp only [weight,wick,trunc,Set.indicator_of_mem hm,kernel,
      show mult 0 = 0 from rfl,show mult 1 = 2 from rfl,show mult 2 = 2 from rfl,pow_zero,mul_one]
    unfold QEstimate.slope covRatio QEstimate.read
    dsimp only [y] at *
    field_simp
  · have hzero (p) : w.rep p (WithLp.toLp 2 (delta z)) = 0 := w.rep_support p (le_of_not_gt hr)
    simp only [wick,kernel,hzero,mul_zero,zero_mul,zero_div,sub_zero]

lemma density_int {C : Sm} (hs : 4 ≤ σ) (hl : 0 < L) (hp : IsPoly L i X)
    (hc : CovBound K₁ C) (he : EvenCov C) (g : ℂ) (w : WeightedKernels) (φ : V) :
    IntegrableOn (density g w C (fieldValue φ)) (tX X) := by
  refine ((Line.wick_integrable hs hl hp hc he w φ).const_mul (g^2)).congr ?_
  filter_upwards [ae_restrict_of_ae (density_ae g w C φ)] with z hz
  rw [hz]; simp [weight,mul_assoc]

def shifted (φ : V) (ζ : Sm) (x : E3) := (ζ : E3 → ℝ) x + fieldValue φ x

lemma shifted_eq (hp : IsPoly L i X) (φ : V) (ζ : Sm) {x : Blk} (hx : x ∈ X)
    {y : E3} (hy : y ∈ cb x) :
    fieldValue (restrictSmooth σ hσ X ζ + φ) y = shifted φ ζ y := by
  let a : X := ⟨x,hx⟩
  rw [shifted,inside hp a hy,inside hp a hy,trace_sum _ _ _ _ (cb_sub_cube hy),
    trace_restrictSmooth _ _ _ (cb_sub_cube hy)]
  simp only [zeroIndex,pa_zero]

lemma shifted_density (hp : IsPoly L i X) (g : ℂ) (w : WeightedKernels) (C : E3 → ℝ)
    (φ : V) (ζ : Sm) {z : Pair} (hz : z ∈ tX X) :
    density g w C (shifted φ ζ) z =
      density g w C (fieldValue (restrictSmooth σ hσ X ζ + φ)) z := by
  obtain ⟨_,ha,_,hb,hx,hy,_⟩ := hz
  simp only [density,shifted_eq hp φ ζ ha hx,shifted_eq hp φ ζ hb hy]

lemma density_meas (g : ℂ) (w : WeightedKernels) (C : Sm) (φ : V) :
    Measurable (fun p : Sm × Pair => density g w C (shifted φ p.1) p.2) := by
  have hf : Measurable fun p : Sm × Pair => shifted φ p.1 p.2.1 :=
    (joint_meas.comp (measurable_fst.prodMk measurable_snd.fst)).add
      ((value_meas φ).comp measurable_snd.fst)
  have hg : Measurable fun p : Sm × Pair => shifted φ p.1 p.2.2 :=
    (joint_meas.comp (measurable_fst.prodMk measurable_snd.snd)).add
      ((value_meas φ).comp measurable_snd.snd)
  have hd : Measurable fun p : Sm × Pair => delta p.2 := delta_meas.comp measurable_snd
  have hc : Measurable fun p : Sm × Pair => (C:E3 → ℝ) (delta p.2) := (sm_cont C).measurable.comp hd
  have hw (k) : Measurable fun p : Sm × Pair => w.rep k (WithLp.toLp 2 (delta p.2)) := by
    have h : Measurable (w.rep k) := (((measurable_norm.pow_const (kernelExponent k)).inv).smul
      (Lp.stronglyMeasurable (w.data k)).measurable).indicator Metric.isOpen_ball.measurableSet
    exact h.comp ((WithLp.measurable_toLp 2 _).comp hd)
  have h (W : ℝ → ℝ → ℝ → ℝ → ℝ) (hW : Continuous (fun p : ℝ × ℝ × ℝ =>
      W p.1 p.2.1 ((C:E3 → ℝ) 0) p.2.2)) :
      Measurable (fun p : Sm × Pair => (W (shifted φ p.1 p.2.1) (shifted φ p.1 p.2.2)
        ((C:E3 → ℝ) 0) ((C:E3 → ℝ) (delta p.2)) : ℂ)) :=
    Complex.measurable_ofReal.comp (hW.measurable.comp (hf.prodMk (hg.prodMk hc)))
  exact ((((hw 0).const_mul 8).mul (h W33 (by unfold W33; fun_prop))).sub
    (((hw 1).const_mul 18).mul (h W22 (by unfold W22; fun_prop))) |>.sub
    (((hw 2).const_mul 24).mul (h W11 (by unfold W11; fun_prop)))).const_mul _

lemma q_moments (H : Params M) (hp : IsPoly L 0 X) (g : ℂ) (w : WeightedKernels) (φ : V) :
    let f := fun ζ z => density g w D.cov.C (shifted φ ζ) z
    Integrable (Function.uncurry f) (M.P.prod (volume.restrict (tX X))) ∧
    Rich M.P (fun ζ => localQ L 0 g D.cov.C w (restrictSmooth σ hσ X ζ + φ)) := by
  intro f
  have := M.probability
  let μ := volume.restrict (tX X)
  let B := max 1 (max K₁ w.kernelNorm)
  have hb : 1 ≤ B := le_max_left _ _
  have hc : CovBound K₁ D.C := fun a ha x hx => (D.shortDistance a ha x hx).1
  have hc' : CovBound B D.C := fun a ha x hx => (hc a ha x hx).trans
    ((le_max_left ..).trans (le_max_right ..))
  have he : EvenCov D.C := D.reflection_C
  let A := (∫ z, ‖weight g z‖ ∂μ) * (24*B)^100
  have hm : Measurable (Function.uncurry f) := density_meas g w D.C φ
  have heq (ζ) : f ζ =ᵐ[μ] density g w D.C (fieldValue (restrictSmooth σ hσ X ζ + φ)) :=
    (ae_restrict_mem (tX_meas X)).mono fun _ hz => shifted_density hp _ _ _ _ _ hz
  have hi (ζ) : Integrable (f ζ) μ :=
    (density_int H.hs H.hl hp hc he g w _).congr (heq ζ).symm
  have hbnd (ζ) : (∫ z, ‖f ζ z‖ ∂μ) ≤ A * radius φ ζ ^ 6 := by
    let v := restrictSmooth σ hσ X ζ + φ
    let s : Scale V := ⟨q,v,1,0,24*B,radius φ ζ,by linarith,by norm_num; linarith,
      (rad φ ζ).1,(rad φ ζ).2,(rad φ ζ).1⟩
    obtain ⟨F,hF,hJ⟩ := wick_poly (w := w) (trace_bound_uniform H.hs) H.hl hp hb
      ((le_max_right ..).trans (le_max_right ..)) hc' he (s := s) rfl le_rfl
    rw [show A * radius φ ζ ^ 6 = ∫ z, ‖weight g z‖ * ((24*B)^100 * radius φ ζ ^ 6) ∂μ by
      rw [integral_mul_const]; unfold A; ring]
    refine integral_mono_ae (hi ζ).norm ((weight_int g X).norm.mul_const _) ?_
    filter_upwards [heq ζ,ae_restrict_of_ae (density_ae g w D.C v),hF v,ae_top (F v)]
      with z hz h h' h''
    change f ζ z = density g w D.C (fieldValue v) z at hz
    rw [hz,h,norm_mul,← h']
    exact mul_le_mul_of_nonneg_left (h''.trans hJ.eval) (norm_nonneg _)
  have ht : Rich M.P (fun ζ => A * radius φ ζ ^ 6) :=
    (Rich.const _).mul ((radius_rich H hp.2 φ).pow 6)
  constructor
  · refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ hi,?_⟩
    refine ht.int.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbnd ζ
  · have hm' := StepReg.read_meas (StepReg.q_reg 0 H.hs H.hl 0 g w D.C hc he) φ
    refine ht.mono hm'.aestronglyMeasurable fun ζ => ?_
    rw [q_eq hp,← integral_congr_ae (heq ζ)]
    exact (norm_integral_le_integral_norm _).trans ((hbnd ζ).trans (le_abs_self _))

lemma density_mean (M : FluctuationLaw D) (g : ℂ) (w : WeightedKernels) (φ : V) (z : Pair) :
    (∫ ζ, density g w D.cov.C (shifted φ ζ) z ∂M.P) =
      density g w (remain D) (fieldValue φ) z := by
  have H := pair_law M z.1 z.2 (fieldValue φ z.1) (fieldValue φ z.2)
  have a := H.mean₆.int.ofReal.const_mul (8*w.rep 0 (WithLp.toLp 2 (delta z)))
  have b := H.mean22.int.ofReal.const_mul (18*w.rep 1 (WithLp.toLp 2 (delta z)))
  have c := H.mean11.int.ofReal.const_mul (24*w.rep 2 (WithLp.toLp 2 (delta z)))
  simp only [density,shifted,integral_const_mul]
  erw [integral_sub (a.sub b) c,integral_sub a b]
  simp only [integral_const_mul,delta]
  erw [integral_complex_ofReal,integral_complex_ofReal,integral_complex_ofReal,
    H.mean₆.eq,H.mean22.eq,H.mean11.eq]
  rw [show remain D 0 = ctAt L ε D.cov from Wick.split D]

theorem q_mean (H : Params M) (hp : IsPoly L 0 X) (g : ℂ) (w : WeightedKernels) (φ : V) :
    (∫ ζ, localQ L 0 g D.cov.C w (restrictSmooth σ hσ X ζ + φ) ∂M.P) =
      ∫ z in tX X, density g w (remain D) (fieldValue φ) z := by
  have := M.probability
  refine Eq.trans (b := ∫ ζ, (∫ z in tX X, density g w D.cov.C (shifted φ ζ) z) ∂M.P)
    (integral_congr_ae (ae_of_all _ fun ζ => ?_)) ?_
  · dsimp only
    rw [q_eq hp]
    exact setIntegral_congr_fun (tX_meas _) fun _ hz => (shifted_density hp _ _ _ _ _ hz).symm
  rw [integral_integral_swap (q_moments H hp g w φ).1]
  exact integral_congr_ae (ae_of_all _ (density_mean M g w φ))

lemma exp_bound {g : ℂ} (hg : 0 < g.re) (m : ℂ) (c : ℝ) (X : Finset Blk) :
    ∃ A : ℝ, ∀ φ : Field σ hσ X, ‖Complex.exp (-potential Set.univ g m c φ)‖ ≤ A := by
  let b := m.re - 6*g.re*c
  let a := 3*g.re*c^2 - m.re*c - b^2/(4*g.re)
  refine ⟨Real.exp (-(∑ _ : X, a)),fun φ => ?_⟩
  rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp,neg_le_neg_iff,potential,Complex.re_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Set.univ_inter]
  let f := fun y => g * (wick4 c (fieldTrace φ x (zeroIndex 2) y) : ℂ) +
    m * (wick2 c (fieldTrace φ x (zeroIndex 2) y) : ℂ)
  have hi : IntegrableOn f (cb x.val) := by
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact (cube_compact x.val.pos) ?_)
      cb_sub_cube
    have ht := ((fieldHasTraces φ).1 x (zeroIndex 2)).1
    unfold f wick4 wick2; fun_prop
  change a ≤ (∫ y in cb x.val, f y).re
  refine le_trans (b := ∫ y in cb x.val, (f y).re) ?_ (integral_re hi).le
  have hv : (∫ _ in cb x.val, a) = a := by simp [Measure.real]
  refine hv.symm.trans_le (integral_mono (integrableOn_const (by rw [cb_vol]; simp)) hi.re
    fun y => ?_)
  let t := fieldTrace φ x (zeroIndex 2) y
  change a ≤ (g * (wick4 c t:ℂ) + m * (wick2 c t:ℂ)).re
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have h : 0 ≤ (2*g.re*t^2+b)^2/(4*g.re) := by positivity
  unfold wick4 wick2 a
  unfold b at *
  field_simp at h ⊢
  nlinarith only [h,sq_nonneg (2*g.re*t^2+(m.re-6*g.re*c))]

lemma exp_rich (H : Params M) {g : ℂ} (hg : 0 < g.re) (m : ℂ) (c : ℝ) (φ : V) :
    Rich M.P (fun ζ => Complex.exp (-potential Set.univ g m c (restrictSmooth σ hσ X ζ + φ))) := by
  have := M.probability
  obtain ⟨A,hA⟩ := exp_bound (hσ := hσ) hg m c X
  exact (Rich.const A).mono
    (StepReg.read_meas (StepReg.potential_reg 0 (trace_bound_uniform H.hs) g m c).neg.exp φ).aestronglyMeasurable
    (fun _ => (hA _).trans (le_abs_self _))

end Quad
end
end ConformalPhi4.BMS.Order.Interpolation
