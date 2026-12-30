import ConformalPhi4.Volume.Band
import ConformalPhi4.TheoremDZero

/-! Factorization of a periodic Gaussian law into any two consecutive bands,
including the degenerate endpoints. -/
open MeasureTheory ProbabilityTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff

variable {L n m q : ℕ} {Δ : ℝ} {D : DCutoff} {γ μ ν : Measure Sm}

def blend (L n : ℕ) (Δ : ℝ) (p : Sm × Sm) : Sm :=
  scl (((L:ℝ)^n)^(-Δ)) ((L:ℝ)^n)⁻¹ p.1 + p.2

lemma blend_eval (L n : ℕ) (Δ : ℝ) (p : Sm × Sm) (x : R3) :
    eval (blend L n Δ p) x =
      ((L:ℝ)^n)^(-Δ) * eval p.1 (((L:ℝ)^n)⁻¹ • x) + eval p.2 x := rfl

lemma blend_measurable (L n : ℕ) (Δ : ℝ) : Measurable (blend L n Δ) :=
  ((scl_meas _ _).comp measurable_fst).add measurable_snd

lemma eval_meas (x : R3) : Measurable (fun φ => eval φ x) := ev_meas_at _

lemma blend_gaussian (hc : D.Gaussian Δ L m q μ) (hf : D.Gaussian Δ L n (index L m q) ν) :
    IsGaussianProcess (fun x φ => eval φ x) ((μ.prod ν).map (blend L n Δ)) := by
  have := hc.1
  have := hf.1
  let θ := fun x : R3 => ((L:ℝ)^n)⁻¹ • x
  let c := ((L:ℝ)^n)^(-Δ)
  refine ⟨fun I => ⟨?_⟩⟩
  let u := fun φ : Sm => I.restrict (fun x => eval φ (θ x))
  let v := fun φ : Sm => I.restrict (fun x => eval φ x)
  have hu : Measurable u := measurable_pi_lambda _ fun _ => eval_meas _
  have hv : Measurable v := measurable_pi_lambda _ fun _ => eval_meas _
  have h₁ : IsGaussian (μ.map u) := ((hc.2.1.comp_right θ).hasGaussianLaw I).isGaussian_map
  have h₂ : IsGaussian (ν.map v) := (hf.2.1.hasGaussianLaw I).isGaussian_map
  let F : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℝ) :=
    c • ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _
  have he : v ∘ blend L n Δ = F ∘ Prod.map u v := rfl
  change IsGaussian (((μ.prod ν).map _).map v)
  rw [Measure.map_map hv (blend_measurable _ _ _),he,
    ← Measure.map_map F.continuous.measurable (hu.prodMap hv),← Measure.map_prod_map _ _ hu hv]
  infer_instance

private lemma second_moment [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g r s : Sm → ℝ) (c : ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hr : MemLp r 2 ν) (hs : MemLp s 2 ν) (hf' : ∫ φ, f φ ∂μ = 0) (hg' : ∫ φ, g φ ∂μ = 0) :
    (∫ p, (c*f p.1+r p.2)*(c*g p.1+s p.2) ∂μ.prod ν) =
      c^2 * (∫ φ, f φ * g φ ∂μ) + ∫ ζ, r ζ * s ζ ∂ν := by
  have i₁ := ((hf.integrable_mul hg).comp_fst ν).const_mul (c^2)
  have i₂ := ((hf.integrable (by norm_num)).mul_prod (hs.integrable (by norm_num))).const_mul c
  have i₃ := ((hg.integrable (by norm_num)).mul_prod (hr.integrable (by norm_num))).const_mul c
  have i₄ := (hr.integrable_mul hs).comp_snd μ
  have e (p : Sm × Sm) : (c*f p.1+r p.2)*(c*g p.1+s p.2) =
      c^2*(f p.1*g p.1) + c*(f p.1*s p.2) + c*(g p.1*r p.2) + r p.2*s p.2 := by ring
  simp_rw [e]
  erw [integral_add ((i₁.add i₂).add i₃) i₄,integral_add (i₁.add i₂) i₃,
    integral_add i₁ i₂,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_fun_fst (fun φ => f φ * g φ),integral_fun_snd (fun φ => r φ * s φ),
    integral_prod_mul f s,integral_prod_mul g r,hf',hg']
  simp

/-- Equality of measures on smooth fields, for any choices of the three laws. -/
theorem gaussian_split (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ)
    (hg : D.Gaussian Δ L (n+m) q γ) (hc : D.Gaussian Δ L m q μ)
    (hf : D.Gaussian Δ L n (index L m q) ν) :
    γ = (μ.prod ν).map (blend L n Δ) := by
  have := hc.1
  have := hf.1
  let j := fun x : E3 => (WithLp.toLp 2 x : R3)
  refine BMS.centeredGaussianSm_ext (hg.2.1.comp_right j)
    ((blend_gaussian hc hf).comp_right j) (fun x => hg.2.2.1 (j x)) ?_ ?_
  · intro x
    let p := ((L:ℝ)^n)⁻¹ • j x
    let c := ((L:ℝ)^n)^(-Δ)
    have h₁ := ((hc.2.1.hasGaussianLaw_eval p).memLp_two.integrable (by norm_num)).comp_fst ν
    have h₂ := ((hf.2.1.hasGaussianLaw_eval (j x)).memLp_two.integrable (by norm_num)).comp_snd μ
    change (∫ φ, eval φ (j x) ∂(μ.prod ν).map (blend L n Δ)) = 0
    rw [integral_map (blend_measurable _ _ _).aemeasurable (eval_meas _).aestronglyMeasurable]
    simp_rw [blend_eval]
    erw [integral_add (h₁.const_mul c) h₂,integral_const_mul,integral_fun_fst (fun φ => eval φ p),
      integral_fun_snd (fun φ => eval φ (j x)),hc.2.2.1,hf.2.2.1]
    simp
  · intro x y
    change (∫ φ, eval φ (j x) * eval φ (j y) ∂γ) =
      (∫ φ, eval φ (j x) * eval φ (j y) ∂(μ.prod ν).map (blend L n Δ))
    rw [integral_map (f := fun φ => eval φ (j x) * eval φ (j y)) (blend_measurable _ _ _).aemeasurable
      ((eval_meas (j x)).mul (eval_meas (j y))).aestronglyMeasurable,split_covariance hL hd hg hc hf]
    exact (second_moment _ _ _ _ _ (hc.2.1.hasGaussianLaw_eval _).memLp_two
      (hc.2.1.hasGaussianLaw_eval _).memLp_two (hf.2.1.hasGaussianLaw_eval _).memLp_two
      (hf.2.1.hasGaussianLaw_eval _).memLp_two (hc.2.2.1 _) (hc.2.2.1 _)).symm

theorem integral_split (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ)
    (hg : D.Gaussian Δ L (n+m) q γ) (hc : D.Gaussian Δ L m q μ)
    (hf : D.Gaussian Δ L n (index L m q) ν)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Sm → E}
    (hi : Integrable F γ) :
    (∫ φ, F φ ∂γ) = ∫ φ, ∫ ζ, F (blend L n Δ (φ,ζ)) ∂ν ∂μ := by
  have := hc.1
  have := hf.1
  rw [gaussian_split hL hd hg hc hf] at hi ⊢
  rw [integral_map (blend_measurable _ _ _).aemeasurable hi.aestronglyMeasurable]
  exact integral_prod _ (hi.comp_measurable (blend_measurable _ _ _))

theorem empty_band (D : DCutoff) (Δ : ℝ) (L q : ℕ) :
    D.Gaussian Δ L 0 q (Measure.dirac 0) := by
  let _ := sm_singletons
  refine ⟨inferInstance,⟨fun I => ⟨?_⟩⟩,fun x => ?_,fun x y => ?_,?_⟩
  · have hm : Measurable (fun ω : Sm => I.restrict (fun x => eval ω x)) :=
      measurable_pi_lambda _ fun i => eval_meas i.val
    rw [Measure.map_dirac' hm]
    infer_instance
  · rw [integral_dirac]; rfl
  · rw [integral_dirac]
    simp [DCutoff.P,Cov141.PU,eval]
  · rw [ae_dirac_eq]; exact fun _ _ => rfl

end
end ConformalPhi4.Volume
