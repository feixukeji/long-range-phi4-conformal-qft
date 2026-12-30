import ConformalPhi4.UV.Auxiliary

/-! 全空间、有限层的无相互作用高斯律。与内部胞腔不同，
每一层在整个空间取样本。 -/
open MeasureTheory ProbabilityTheory Finset
namespace ConformalPhi4.Flow.FC.UV.Aux
noncomputable section
open BMS Volume
open private second_moment from ConformalPhi4.Volume.Split
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
    (O : Orbit P e)

def law : ℕ → Measure Sm
  | 0 => Measure.dirac 0
  | n+1 => ((O.J n).M.P.prod (law n)).map (blend P.L n O.S.D.Δ)

instance law_prob (n : ℕ) : IsProbabilityMeasure (law O n) := by
  induction n with
  | zero => rw [law]; infer_instance
  | succ n ih =>
    have := (O.J n).M.probability
    rw [law]
    exact Measure.isProbabilityMeasure_map (blend_measurable ..).aemeasurable

def process (x : E3) (φ : Sm) := (φ : E3 → ℝ) x

theorem gaussian (n : ℕ) : IsGaussianProcess process (law O n) := by
  induction n with
  | zero =>
    rw [law]
    refine ⟨fun I => ⟨?_⟩⟩
    have hm : Measurable (fun ω : Sm => I.restrict (ω:E3 → ℝ)) :=
      measurable_pi_lambda _ fun x => ev_meas_at _
    erw [Measure.map_dirac' hm]
    infer_instance
  | succ n ih =>
    rw [law]
    let c := ((P.L:ℝ)^n)^(-O.S.D.Δ)
    let θ := fun x : E3 => ((P.L:ℝ)^n)⁻¹ • x
    have := (O.J n).M.probability
    refine ⟨fun I => ⟨?_⟩⟩
    let u := fun φ : Sm => I.restrict (fun x => process (θ x) φ)
    let v := fun φ : Sm => I.restrict (φ:E3 → ℝ)
    have hu : Measurable u := measurable_pi_lambda _ fun _ => ev_meas_at _
    have hv : Measurable v := measurable_pi_lambda _ fun _ => ev_meas_at _
    have h₁ : IsGaussian ((O.J n).M.P.map u) :=
      (((O.J n).M.gaussian.comp_right θ).hasGaussianLaw I).isGaussian_map
    have h₂ : IsGaussian ((law O n).map v) := (ih.hasGaussianLaw I).isGaussian_map
    let F : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℝ) :=
      c • ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _
    have he : v ∘ blend P.L n O.S.D.Δ = F ∘ Prod.map u v := rfl
    change IsGaussian ((((O.J n).M.P.prod (law O n)).map _).map v)
    rw [Measure.map_map hv (blend_measurable _ _ _),he,
      ← Measure.map_map F.continuous.measurable (hu.prodMap hv),← Measure.map_prod_map _ _ hu hv]
    infer_instance

lemma centered (n : ℕ) (x : E3) : ∫ φ, process x φ ∂law O n = 0 := by
  induction n with
  | zero =>
    let := sm_singletons
    rw [law,integral_dirac]; rfl
  | succ n ih =>
    let p := ((P.L:ℝ)^n)⁻¹ • x
    let c := ((P.L:ℝ)^n)^(-O.S.D.Δ)
    let M := (O.J n).M
    have := M.probability
    have hi := ((M.gaussian.hasGaussianLaw_eval p).memLp_two.integrable (by norm_num)).comp_fst (law O n)
    have hi' := (((gaussian O n).hasGaussianLaw_eval x).memLp_two.integrable (by norm_num)).comp_snd M.P
    rw [law,integral_map (blend_measurable _ _ _).aemeasurable
      (show Measurable (process x) from ev_meas_at _).aestronglyMeasurable]
    change (∫ z, c * process p z.1 + process x z.2 ∂M.P.prod (law O n)) = 0
    erw [integral_add (hi.const_mul c) hi',integral_const_mul,integral_fun_fst (process p),
      integral_fun_snd (process x),ih]
    have he : (∫ φ, process p φ ∂M.P) = 0 := M.centered _
    simp only [he,smul_zero,mul_zero,add_zero]

theorem expectation (n : ℕ) (x y : E3) :
    ∫ φ, process x φ * process y φ ∂law O n = bands O.S.D P.L n (x-y) := by
  induction n with
  | zero =>
    let := sm_singletons
    rw [law,integral_dirac]
    simp only [bands,range_zero,sum_empty]
    exact zero_mul _
  | succ n ih =>
    let p := ((P.L:ℝ)^n)⁻¹ • x
    let q := ((P.L:ℝ)^n)⁻¹ • y
    let c := ((P.L:ℝ)^n)^(-O.S.D.Δ)
    let M := (O.J n).M
    have := M.probability
    rw [law,integral_map (f := fun φ => process x φ * process y φ)
      (blend_measurable _ _ _).aemeasurable
      ((ev_meas_at x).mul (ev_meas_at y)).aestronglyMeasurable]
    refine (second_moment (process p) (process q) (process x) (process y) c
      (M.gaussian.hasGaussianLaw_eval p).memLp_two (M.gaussian.hasGaussianLaw_eval q).memLp_two
      ((gaussian O n).hasGaussianLaw_eval x).memLp_two ((gaussian O n).hasGaussianLaw_eval y).memLp_two
      (M.centered _) (M.centered _)).trans ?_
    have he : ∫ φ, process p φ * process q φ ∂M.P =
        noiseGamma O.S.D P.L n (((P.L:ℝ)^n)⁻¹ • (x-y)) := by
      rw [smul_sub]
      exact (M.covariance p q).trans (congrFun (O.norm.gamma n) _)
    rw [he,ih,bands,bands,sum_range_succ,add_comm]

theorem auxiliary {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (law O m) ∧ IsGaussianProcess process (law O m) ∧
    (∀ x, ∫ φ, process x φ ∂law O m = 0) ∧
    ∀ x y, (∫ φ, process x φ * process y φ ∂law O m) =
      covariance O.S.D ((P.L:ℝ)^m) (x-y) :=
  ⟨law_prob O m,gaussian O m,centered O m,fun x y => (expectation O m x y).trans (prefix_eq O hm _)⟩

end
end ConformalPhi4.Flow.FC.UV.Aux
