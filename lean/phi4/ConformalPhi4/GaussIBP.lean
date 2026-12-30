/-
高斯分部积分：`E[X F(φ)] = E[(D_k F)(φ)]`，`k(y) = E[X φ(y)]`，`φ` 是取值于 `C^∞(ℝ³)` 的高斯场。
一维情形是 Stein 恒等式；一般情形把 `φ` 分解为 `ψ + (X/v) k`，`ψ` 与 `X` 独立。
-/
import ConformalPhi4.FieldC
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Ward1

open Flow.FC

abbrev E3 := Fin 3 → ℝ

lemma hasDerivAt_pdf (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / v) * gaussianPDFReal 0 v x) x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * v)) (-(x / v)) x := by
    have h2 := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * (v : ℝ))
    refine h2.congr_deriv ?_
    simp; field_simp
  rw [gaussianPDFReal_def]
  refine ((h1.exp).const_mul _).congr_deriv ?_
  simp only; ring

/-- 一维 Stein 恒等式。 -/
theorem stein {v : ℝ≥0} (hv : v ≠ 0) {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (h1 : Integrable (fun x => x * g x) (gaussianReal 0 v)) (h2 : Integrable g' (gaussianReal 0 v)) :
    ∫ x, x * g x ∂gaussianReal 0 v = v * ∫ x, g' x ∂gaussianReal 0 v := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have key : ∀ f : ℝ → ℝ, Integrable f (gaussianReal 0 v) ↔ Integrable (fun x => gaussianPDFReal 0 v x * f x) := by
    intro f
    rw [gaussianReal_of_var_ne_zero _ hv]
    rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul]
  rw [key] at h1 h2
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  set ρ := gaussianPDFReal 0 v with hρ
  have hc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hρc : Continuous ρ := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pdf v hv x).continuousAt
  have hd : ∀ x, HasDerivAt (fun x => ρ x * g x) (ρ x * g' x - (v : ℝ)⁻¹ * (ρ x * (x * g x))) x := fun x =>
    ((hasDerivAt_pdf v hv x).mul (hg x)).congr_deriv (by rw [← hρ]; field_simp; ring)
  have hi : Integrable fun x => ρ x * g x := by
    have h3 : IntegrableOn (fun x => ρ x * g x) (Icc (-1) 1) := (hρc.mul hc).continuousOn.integrableOn_Icc
    have h4 := h1.norm.add (h3.integrable_indicator measurableSet_Icc).norm
    refine h4.mono' (hρc.mul hc).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hx]; linarith [norm_nonneg (ρ x * (x * g x))]
    · rw [indicator_of_notMem hx, norm_zero, add_zero]
      have : 1 ≤ |x| := by
        by_contra h; push Not at h; exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
      have e : ρ x * (x * g x) = x * (ρ x * g x) := by ring
      rw [e, norm_mul x]
      exact le_mul_of_one_le_left (norm_nonneg (ρ x * g x)) (show 1 ≤ ‖x‖ from this)
  have h5 := integral_eq_zero_of_hasDerivAt_of_integrable hd (h2.sub (h1.const_mul _)) hi
  rw [integral_sub h2 (h1.const_mul _), integral_const_mul] at h5
  rw [sub_eq_zero] at h5
  rw [h5, mul_inv_cancel_left₀ hv']

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **高斯分部积分。** -/
theorem ibp {φ : Ω → Sm} (hφ : Measurable φ) {X : Ω → ℝ} (hX : Measurable X)
    (hG : IsGaussianProcess (fun (t : Option E3) ω => t.elim (X ω) fun y => (φ ω : E3 → ℝ) y) P)
    (hX0 : ∫ ω, X ω ∂P = 0) {k : Sm} (hk : ∀ y, ∫ ω, X ω * (φ ω : E3 → ℝ) y ∂P = (k : E3 → ℝ) y)
    {F F' : Sm → ℝ} (hF : Measurable F) (hF' : Measurable F')
    (hd : ∀ ψ : Sm, HasDerivAt (fun s : ℝ => F (ψ + s • k)) (F' ψ) 0)
    (h1 : Integrable (fun ω => X ω * F (φ ω)) P) (h2 : Integrable (fun ω => F' (φ ω)) P) :
    ∫ ω, X ω * F (φ ω) ∂P = ∫ ω, F' (φ ω) ∂P := by
  have hXl : HasGaussianLaw X P := hG.hasGaussianLaw_eval none
  have hyl : ∀ y, HasGaussianLaw (fun ω => (φ ω : E3 → ℝ) y) P := fun y => hG.hasGaussianLaw_eval (some y)
  set v : ℝ≥0 := Var[X; P].toNNReal with hv
  have hlaw : P.map X = gaussianReal 0 v := by
    have := hXl.map_eq_gaussianReal
    rwa [hX0] at this
  have hvv : (v : ℝ) = ∫ ω, X ω * X ω ∂P := by
    rw [hv, Real.coe_toNNReal _ (variance_nonneg _ _), variance_eq_integral hX.aemeasurable, hX0]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only; ring
  have hd' : ∀ (ψ : Sm) (s : ℝ), HasDerivAt (fun s : ℝ => F (ψ + s • k)) (F' (ψ + s • k)) s := by
    intro ψ s
    have h3 := hd (ψ + s • k)
    have h4 : (fun r : ℝ => F (ψ + r • k)) = (fun r : ℝ => F (ψ + s • k + r • k)) ∘ fun r => r - s := by
      funext r
      simp only [Function.comp]
      congr 1
      have e : r • k = s • k + (r - s) • k := by rw [← add_smul]; congr 1; ring
      rw [e, add_assoc]
    rw [h4]
    have h5 : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
    have h6 : HasDerivAt (fun r : ℝ => F (ψ + s • k + r • k)) (F' (ψ + s • k)) (s - s) := by rwa [sub_self]
    simpa using HasDerivAt.comp (h := fun r : ℝ => r - s) s h6 h5
  by_cases hv0 : v = 0
  · -- 退化情形
    have hX' : X =ᵐ[P] 0 := by
      have h3 : ∫ ω, X ω * X ω ∂P = 0 := by rw [← hvv, hv0]; rfl
      have h4 : Integrable (fun ω => X ω * X ω) P := by
        have := (hXl.memLp_two).integrable_sq
        exact this.congr (ae_of_all _ fun ω => by simp only; ring)
      have h5 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (X ω)) h4).1 h3
      filter_upwards [h5] with ω hω
      exact mul_self_eq_zero.1 hω
    have hk0 : k = 0 := by
      ext y
      rw [← hk y]
      have : (fun ω => X ω * (φ ω : E3 → ℝ) y) =ᵐ[P] 0 := by
        filter_upwards [hX'] with ω hω
        rw [hω]; simp
      rw [integral_congr_ae this]; simp
    have hF0 : ∀ ψ, F' ψ = 0 := fun ψ => by
      have h3 := hd ψ
      rw [hk0] at h3
      simp only [smul_zero, add_zero] at h3
      exact h3.unique (hasDerivAt_const 0 (F ψ))
    have h3 : (fun ω => X ω * F (φ ω)) =ᵐ[P] 0 := by
      filter_upwards [hX'] with ω hω
      rw [hω]; simp
    rw [integral_congr_ae h3]
    simp [hF0]
  · have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv0
    set ψ : Ω → Sm := fun ω => φ ω + (-(v : ℝ)⁻¹ * X ω) • k with hψ
    have hψm : Measurable ψ := meas_iff.2 fun y =>
      ((ev_meas_at y).comp hφ).add ((measurable_const.mul hX).mul measurable_const)
    have hψy : ∀ ω y, (ψ ω : E3 → ℝ) y = (φ ω : E3 → ℝ) y + (-(v : ℝ)⁻¹ * X ω) * (k : E3 → ℝ) y := fun _ _ => rfl
    have hG' : IsGaussianProcess (Sum.elim (fun (y : E3) ω => (ψ ω : E3 → ℝ) y) fun (_ : Unit) => X) P := by
      classical
      refine hG.of_isGaussianProcess fun s => ?_
      rcases s with y | _
      · refine ⟨{none, some y}, ContinuousLinearMap.proj (R := ℝ) (⟨some y, by simp⟩ : ({none, some y} : Finset (Option E3)))
          + (-(v : ℝ)⁻¹ * (k : E3 → ℝ) y) •
            ContinuousLinearMap.proj (R := ℝ) (⟨none, by simp⟩ : ({none, some y} : Finset (Option E3))), fun ω => ?_⟩
        simp only [Sum.elim_inl, hψy, _root_.add_apply, _root_.smul_apply,
          ContinuousLinearMap.proj_apply, Finset.restrict, Option.elim, smul_eq_mul]
        ring
      · exact ⟨{none}, ContinuousLinearMap.proj (R := ℝ) (⟨none, by simp⟩ : ({none} : Finset (Option E3))), fun ω => rfl⟩
    have hψl : ∀ y, HasGaussianLaw (fun ω => (ψ ω : E3 → ℝ) y) P := fun y => hG'.hasGaussianLaw_eval (Sum.inl y)
    have hind : IndepFun ψ X P := by
      have h3 := hG'.indepFun_of_covariance_eq_zero (fun y => ((ev_meas_at y).comp hψm).aemeasurable)
        (fun _ => hX.aemeasurable) fun y _ => by
          rw [covariance_eq_sub ((hψl y).memLp_two) (hXl.memLp_two), hX0, mul_zero, sub_zero]
          have h4 : ∀ ω, ((fun ω => (ψ ω : E3 → ℝ) y) * X) ω =
              X ω * (φ ω : E3 → ℝ) y + (-(v : ℝ)⁻¹ * (k : E3 → ℝ) y) * (X ω * X ω) := fun ω => by
            simp only [Pi.mul_apply, hψy]; ring
          rw [integral_congr_ae (ae_of_all _ h4), integral_add, integral_const_mul, hk, ← hvv]
          · field_simp; ring
          · exact (hXl.memLp_two).integrable_mul (hyl y).memLp_two
          · exact ((hXl.memLp_two).integrable_mul hXl.memLp_two).const_mul _
      have h5 : IndepFun (fun ω (y : E3) => (ψ ω : E3 → ℝ) y) X P := by
        have := h3.comp (φ := id) (ψ := fun f : Unit → ℝ => f ()) measurable_id (measurable_pi_apply (X := fun _ : Unit => ℝ) ())
        exact this
      rw [IndepFun_iff_Indep] at h5 ⊢
      refine indep_of_indep_of_le_left h5 ?_
      rw [show MeasurableSpace.comap ψ inferInstance = MeasurableSpace.comap (fun ω (y : E3) => (ψ ω : E3 → ℝ) y)
        inferInstance from ?_]
      change MeasurableSpace.comap ψ (MeasurableSpace.comap _ _) = _
      rw [MeasurableSpace.comap_comp]; rfl
    have hjoint : P.map (fun ω => (ψ ω, X ω)) = (P.map ψ).prod (gaussianReal 0 v) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hψm.aemeasurable hX.aemeasurable).1 hind, hlaw]
    have hφψ : ∀ ω, φ ω = ψ ω + ((v : ℝ)⁻¹ * X ω) • k := fun ω => by
      rw [hψ]; simp only; rw [add_assoc, ← add_smul]; simp
    have hpair : Measurable fun ω => (ψ ω, X ω) := hψm.prodMk hX
    have hT : Measurable fun q : Sm × ℝ => q.1 + ((v : ℝ)⁻¹ * q.2) • k :=
      measurable_fst.add ((measurable_const.mul measurable_snd).smul measurable_const)
    have : IsProbabilityMeasure (P.map ψ) := Measure.isProbabilityMeasure_map hψm.aemeasurable
    have g1 : Integrable (fun q : Sm × ℝ => q.2 * F (q.1 + ((v : ℝ)⁻¹ * q.2) • k)) ((P.map ψ).prod (gaussianReal 0 v)) := by
      rw [← hjoint]
      refine (integrable_map_measure (measurable_snd.mul (hF.comp hT)).aestronglyMeasurable hpair.aemeasurable).2 ?_
      refine h1.congr (ae_of_all _ fun ω => ?_)
      simp only [Function.comp, Pi.mul_apply, ← hφψ]
    have g2 : Integrable (fun q : Sm × ℝ => F' (q.1 + ((v : ℝ)⁻¹ * q.2) • k)) ((P.map ψ).prod (gaussianReal 0 v)) := by
      rw [← hjoint]
      refine (integrable_map_measure (hF'.comp hT).aestronglyMeasurable hpair.aemeasurable).2 ?_
      refine h2.congr (ae_of_all _ fun ω => ?_)
      simp only [Function.comp, Pi.mul_apply, ← hφψ]
    have e1 : ∫ ω, X ω * F (φ ω) ∂P = ∫ q : Sm × ℝ, q.2 * F (q.1 + ((v : ℝ)⁻¹ * q.2) • k) ∂(P.map ψ).prod (gaussianReal 0 v) := by
      rw [← hjoint]
      refine Eq.trans ?_ (integral_map hpair.aemeasurable (measurable_snd.mul (hF.comp hT)).aestronglyMeasurable).symm
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Function.comp, Pi.mul_apply, ← hφψ]
    have e2 : ∫ ω, F' (φ ω) ∂P = ∫ q : Sm × ℝ, F' (q.1 + ((v : ℝ)⁻¹ * q.2) • k) ∂(P.map ψ).prod (gaussianReal 0 v) := by
      rw [← hjoint]
      refine Eq.trans ?_ (integral_map hpair.aemeasurable (hF'.comp hT).aestronglyMeasurable).symm
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Function.comp, ← hφψ]
    rw [e1, e2, integral_prod _ g1, integral_prod _ g2]
    refine integral_congr_ae ?_
    filter_upwards [g1.prod_right_ae, g2.prod_right_ae] with χ i1 i2
    have hdg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => F (χ + ((v : ℝ)⁻¹ * x) • k)) ((v : ℝ)⁻¹ * F' (χ + ((v : ℝ)⁻¹ * x) • k)) x := by
      intro x
      have h6 : HasDerivAt (fun x : ℝ => (v : ℝ)⁻¹ * x) (v : ℝ)⁻¹ x := by
        simpa using (hasDerivAt_id x).const_mul (v : ℝ)⁻¹
      exact ((hd' χ _).comp x h6).congr_deriv (mul_comm _ _)
    have h7 := stein hv0 hdg i1 (i2.const_mul _)
    rw [h7, integral_const_mul, mul_inv_cancel_left₀ hv']

end Ward1

end ConformalPhi4
