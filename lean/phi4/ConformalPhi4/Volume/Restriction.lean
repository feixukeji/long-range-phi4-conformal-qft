import ConformalPhi4.Volume.Geometry
import ConformalPhi4.Volume.Shell
import ConformalPhi4.TheoremDOrbit

/-! Equality in law of the whole restriction to a lifted region. This includes
all evaluation points at once, and thus all measurable local products. -/
open MeasureTheory ProbabilityTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS

-- Finite-dimensional argument as in BMSGaussianSymmetry, now used for a
-- restriction of the process with a possibly uncountable index set.
private theorem centered_vector {ι : Type*} [Fintype ι]
    {μ ν : Measure (ι → ℝ)} [IsGaussian μ] [IsGaussian ν]
    (hμ : ∀ i, ∫ x, x i ∂μ = 0) (hν : ∀ i, ∫ x, x i ∂ν = 0)
    (hcov : ∀ i j, ∫ x, x i * x j ∂μ = ∫ x, x i * x j ∂ν) : μ = ν := by
  classical
  let pr (i : ι) : StrongDual ℝ (ι → ℝ) := ContinuousLinearMap.proj i
  have h₂μ : MemLp id 2 μ := IsGaussian.memLp_two_id
  have h₂ν : MemLp id 2 ν := IsGaussian.memLp_two_id
  apply IsGaussian.ext_covarianceBilinDual
  · funext i
    change pr i (∫ x, id x ∂μ) = pr i (∫ x, id x ∂ν)
    rw [← (pr i).integral_comp_comm (h₂μ.integrable (by norm_num)),
      ← (pr i).integral_comp_comm (h₂ν.integrable (by norm_num))]
    exact (hμ i).trans (hν i).symm
  · have hpr i j : covarianceBilinDual μ (pr i) (pr j) = covarianceBilinDual ν (pr i) (pr j) := by
      rw [covarianceBilinDual_apply h₂μ, covarianceBilinDual_apply h₂ν]
      change (∫ x, (x i - ∫ z, z i ∂μ) * (x j - ∫ z, z j ∂μ) ∂μ) =
        (∫ x, (x i - ∫ z, z i ∂ν) * (x j - ∫ z, z j ∂ν) ∂ν)
      simp only [hμ, hν, sub_zero, hcov]
    have hs (A : StrongDual ℝ (ι → ℝ)) : A = ∑ i, A (Pi.single i 1) • pr i := by
      ext x
      rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : ι => ℝ) A x]
      simp only [_root_.sum_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, pr,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [show Pi.single i (x i) = x i • (Pi.single i (1 : ℝ)) by
        funext j
        by_cases h : j = i <;> simp [h], map_smul]
      exact mul_comm _ _
    apply ContinuousLinearMap.ext
    intro A
    apply ContinuousLinearMap.ext
    intro B
    rw [hs A, hs B]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, hpr]

theorem observe_eq {S : Set R3} {μ ν : Measure Sm}
    (hg : IsGaussianProcess (fun x φ => DCutoff.eval φ x) μ)
    (hg' : IsGaussianProcess (fun x φ => DCutoff.eval φ x) ν)
    (hm : ∀ x ∈ S, ∫ φ, DCutoff.eval φ x ∂μ = 0)
    (hn : ∀ x ∈ S, ∫ φ, DCutoff.eval φ x ∂ν = 0)
    (hc : ∀ x ∈ S, ∀ y ∈ S, (∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂μ) =
      ∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂ν) :
    μ.map (observe S) = ν.map (observe S) := by
  have := hg.isProbabilityMeasure
  have := hg'.isProbabilityMeasure
  apply IsProjectiveLimit.unique (P := fun I => (μ.map (observe S)).map I.restrict) (fun I => rfl)
  intro I
  have hI : Measurable (I.restrict : (S → ℝ) → I → ℝ) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  change (ν.map (observe S)).map I.restrict = (μ.map (observe S)).map I.restrict
  rw [Measure.map_map hI (measurable_observe S), Measure.map_map hI (measurable_observe S)]
  have hμ : IsGaussian (μ.map (I.restrict ∘ observe S)) :=
    ((hg.comp_right (Subtype.val : S → R3)).hasGaussianLaw I).isGaussian_map
  have hν : IsGaussian (ν.map (I.restrict ∘ observe S)) :=
    ((hg'.comp_right (Subtype.val : S → R3)).hasGaussianLaw I).isGaussian_map
  have hr (τ : Measure Sm) : AEMeasurable (I.restrict ∘ observe S) τ :=
    (hI.comp (measurable_observe S)).aemeasurable
  apply centered_vector
  · intro i
    rw [integral_map (hr ν) (measurable_pi_apply i).aestronglyMeasurable]
    exact hn _ i.val.property
  · intro i
    rw [integral_map (hr μ) (measurable_pi_apply i).aestronglyMeasurable]
    exact hm _ i.val.property
  · intro i j
    rw [integral_map (hr ν) (by fun_prop),integral_map (hr μ) (by fun_prop)]
    exact (hc _ i.val.property _ j.val.property).symm

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {a : ℕ} {γ : Measure Sm} {X : Finset (Site a)} {f : Site a → Grid}

def liftedRegion (L : ℕ) (X : Finset (Site a)) (f : Site a → Grid) : Set R3 :=
  {x | ∃ b ∈ X, InBox L (f b) x}

theorem lifted_law (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (hg : ShellLaw D (scalingDimension ε) a P.L γ) (hb : Narrow X f) :
    γ.map (observe (liftedRegion P.L X f)) = A.J.M.P.map (observe (liftedRegion P.L X f)) := by
  refine observe_eq hg.2.1 (A.J.M.gaussian.comp_right (WithLp.ofLp : R3 → E3))
    (fun x _ => hg.2.2.1 x) (fun x _ => A.J.M.centered _) ?_
  rintro x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩
  rw [shell_local ha P.odd.pos hg hx hy (hb _ hu _ hv)]
  symm
  exact (A.J.M.covariance (WithLp.ofLp x) (WithLp.ofLp y)).trans (by rw [A.gamma]; rfl)

theorem lifted_integral (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (hg : ShellLaw D (scalingDimension ε) a P.L γ) (hb : Narrow X f)
    {F : (liftedRegion P.L X f → ℝ) → ℂ} (hm : Measurable F) :
    (∫ ζ, F (observe (liftedRegion P.L X f) ζ) ∂γ) =
      ∫ ζ, F (observe (liftedRegion P.L X f) ζ) ∂A.J.M.P := by
  rw [← integral_map (measurable_observe _).aemeasurable hm.aestronglyMeasurable,
    lifted_law A ha hg hb,integral_map (measurable_observe _).aemeasurable hm.aestronglyMeasurable]

theorem short_law (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (hg : ShellLaw D (scalingDimension ε) a P.L γ) (hx : X.card < a) :
    ∃ f, Lift X f ∧ Narrow X f ∧
      γ.map (observe (liftedRegion P.L X f)) = A.J.M.P.map (observe (liftedRegion P.L X f)) := by
  obtain ⟨f,h,hb⟩ := lift_short hx
  exact ⟨f,h,hb,lifted_law A ha hg hb⟩

end
end ConformalPhi4.Volume
