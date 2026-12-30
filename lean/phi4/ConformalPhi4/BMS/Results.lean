import ConformalPhi4.BMS.Estimates
import ConformalPhi4.TheoremFAssembly
import ConformalPhi4.TheoremDPoint
import ConformalPhi4.Point.NonGaussian
import ConformalPhi4.UV.Marked.Result
import ConformalPhi4.UV.Paired

/-! 一步估计的推论。各族保留原有的模型参数和取极限的次序。 -/

open MeasureTheory Set Filter Topology
namespace ConformalPhi4
namespace BMS
open Flow Flow.FC

theorem existsPlan {ρ : Mollifier R3} (N : NoiseBasis ρ) : Nonempty (Plan N) :=
  exists_plan bmsEstimates N

theorem criticalFamily (ρ : Mollifier R3) :
    ∃ (N : NoiseBasis ρ) (P : Plan N), ∀ᶠ e in 𝓝[>] 0,
      ∃ (S : Stage P e) (J : ℕ → S.rg.Shell), RG.Normalized J S.D ∧
        ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
          ∀ g ∈ Ioo g₁ g₂, S.Critical J g (μc g) :=
  criticalFamily_of_BMS bmsEstimates ρ

theorem comparisonPlans {ρ : Mollifier R3} (N : NoiseBasis ρ) :
    ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧ ComparisonPlan P :=
  comparison_plans bmsEstimatesOrder9 bmsEstimatesOrder10 N

end BMS

namespace Volume
open Flow Flow.FC Flow.FC.DCutoff BMS

theorem limitInput {ρ : Mollifier R3} (N : NoiseBasis ρ) :
    ∃ K₃ > 0, ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧
      P.atWeight 10 ∧ P.atWeight 14 ∧ Boosted P 27 ∧ Boosted P 81 ∧
      (∀ D : DCutoff, Limit.Input D P) ∧
      ∃ CL₃ G₃ : ℝ, ∃ e₃ > 0, ∀ ε ∈ Ioc 0 e₃, ∀ g ∈ Ioc 0 (P.A*ε),
        ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
        LocalEstimates N.K₁ K₃ P.Kv CL₃ P.A (P.κ/2) (P.κ'/2) P.c (1/8) G₃
          6 P.L (by decide) ε g 0 D M :=
  limit_input_of_BMS bmsEstimates N

theorem finiteFamily {D : DCutoff} (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ) (L₀ : ℕ), 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.atWeight 10 ∧ P.atWeight (10+4) ∧
        ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
          P.A*ε ≤ 1 ∧ D.MarkedBound P 10 ε C ∧ D.RestBound P 10 ε B ∧
          ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
            0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
              FiniteLaws D L (scalingDimension ε) g (μc g) :=
  finiteFamily_of_BMS bmsEstimates hD

end Volume

namespace Limit
open Flow Flow.FC Volume BMS
variable {D : DCutoff}

theorem wardInterval (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, WardInterval D P ε :=
  wardInterval_of_BMS bmsEstimates hD

theorem fixedPointInterval (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ ∃ U : PairPlan P, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, FixedPointInterval D U ε :=
  fixedPointInterval_of_BMS bmsEstimates hD

theorem pointInterval (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, PointInterval D P ε :=
  pointInterval_of_BMS bmsEstimates hD

end Limit

namespace Flow.FC
open BMS

theorem DCutoff.criticalFamily {D : DCutoff} (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ) (L₀ : ℕ), 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.atWeight 10 ∧ P.atWeight (10+4) ∧ ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
        P.A*ε ≤ 1 ∧ ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
          0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
            ∀ n m q, ∃! ν, D.IsCut (scalingDimension ε) g (μc g) L n m q ν :=
  DCutoff.criticalFamily_of_BMS bmsEstimates hD

theorem theoremFDataFamily : TheoremFDataFamily :=
  theoremFDataFamily_of_BMS bmsEstimates

theorem theoremFLimitFamily : TheoremFLimitFamily :=
  theoremFLimitFamily_of_data theoremFDataFamily

theorem theoremDWardFamily : TheoremDWardFamily :=
  theoremDWardFamily_of_BMS bmsEstimates

theorem theoremDPointFamily : TheoremDPointFamily :=
  theoremDPointFamily_of_BMS bmsEstimates

section Reference
open DCutoff Volume Limit

theorem theoremDSymmetryFamily :
    ∀ D : DCutoff, (∃ x, D.g x ≠ 0) → ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
        let Δ := (3 - ε) / 4
        ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Law),
          0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧
          (∀ g ∈ Ioo g₁ g₂, D.IsLimit Δ g (μc g) L ν) ∧
          DScale Δ ν ∧ DExpWard Δ ν ∧ IsScaleInvariantField Δ ν ∧ MomentDetermined ν ∧
          (∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) ∧
          (∀ (n : ℕ) (f : Fin n → Test), Integrable (fun φ => ∏ i, φ (f i)) ν) ∧
          ∀ S, HasPointwiseCorrelations ν S → GloballyConformal Δ S :=
  theoremDSymmetryFamily_of_BMS bmsEstimates

theorem theoremDNonGaussianFamily :
    ∀ D : DCutoff, (∃ x, D.g x ≠ 0) → ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
        let Δ := (3 - ε) / 4
        ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Law),
          0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧
          (∀ g ∈ Ioo g₁ g₂, D.IsLimit Δ g (μc g) L ν) ∧
          DScale Δ ν ∧ DExpWard Δ ν ∧ IsScaleInvariantField Δ ν ∧ NonGaussian ν ∧
          MomentDetermined ν ∧ Point.contrast ν (Dynamics.localTest D) < 0 ∧
          ∀ S, HasPointwiseCorrelations ν S → GloballyConformal Δ S :=
  theoremDNonGaussianFamily_of_BMS bmsEstimates

end Reference

theorem laplaceEstimates : LaplaceEstimates :=
  laplaceEstimates_of_BMS bmsEstimatesOrder9

theorem uvEstimates : UVEstimates := LaplaceEstimates.sufficient laplaceEstimates

theorem theoremUVFamily : TheoremUVFamily :=
  theoremUVFamily_of_BMS bmsEstimatesOrder9 bmsEstimatesOrder10

namespace UV
open DCutoff
variable {D : DCutoff} {t : ℝ → ℝ} {ρ σ : Mollifier R3} {N : NoiseBasis ρ}
    {M : NoiseBasis σ} {μ : ℝ → Law}

theorem referencePlans (hd : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), Available D N :=
  reference_plans bmsEstimates hd

theorem commonReference (hd : ∃ x, D.g x ≠ 0) :
    ∃ (σ : Mollifier R3) (M : NoiseBasis σ) (μ : ℝ → Law), Common D M μ :=
  reference_of_nine bmsEstimatesOrder9 hd

theorem smoothPlans (h : Shape D t) (ρ : Mollifier R3) :
    ∃ N : NoiseBasis ρ, Matched D t N ∧
      ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧ ComparisonPlan P ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), SmoothWindow D t P ε ∧ ∀ O : Orbit P ε, O.Ten :=
  smooth_plans bmsEstimatesOrder9 bmsEstimatesOrder10 h ρ

theorem cutoffEstimates (hs : Shape D t) : CutoffEstimates D t := uvEstimates hs

theorem polymerComparisonFamily (hs : Shape D t) :
    ∀ {ρ : Mollifier R3} {N : NoiseBasis ρ}, Matched D t N →
      ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P → PolymerComparison D t P :=
  polymerComparison_of_BMS bmsEstimatesOrder9 bmsEstimatesOrder10 hs

theorem Marked.realFamily (hs : Shape D t) :
    ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P → Marked.RealEstimates D t P :=
  Marked.realEstimates bmsEstimatesOrder9 hs

theorem Common.windowsFor (h : Common D M μ) (hs : Shape D t) (ρ : Mollifier R3) :
    ∃ e > (0:ℝ), ∀ ε ∈ Ioc 0 e, Window (scalingDimension ε) ρ (amplify (t ε) (μ ε)) :=
  h.windows bmsEstimatesOrder9 bmsEstimatesOrder10 hs (cutoffEstimates hs) ρ

theorem Common.paired (h : Common D M μ) (hs : Shape D t) (ρ : Mollifier R3) :
    ∃ N : NoiseBasis ρ, Matched D t N ∧ ∀ L₀ : ℕ, ∃ P : Plan N, L₀ ≤ P.L ∧
      ComparisonPlan P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ht : 0 < t ε,
        PairedWindow (bump D (t ε) ht) P ε (amplify (t ε) (μ ε)) :=
  Common.prepare bmsEstimatesOrder9 bmsEstimatesOrder10 hs h ρ

theorem pairedFamily :
    ∃ (D : DCutoff) (t : ℝ → ℝ) (σ : Mollifier R3) (M : NoiseBasis σ) (μ : ℝ → Law),
      Shape D t ∧ Common D M μ ∧ ∀ ρ : Mollifier R3,
        ∃ N : NoiseBasis ρ, Matched D t N ∧ ∀ L₀ : ℕ, ∃ P : Plan N, L₀ ≤ P.L ∧
          ComparisonPlan P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ht : 0 < t ε,
            PairedWindow (bump D (t ε) ht) P ε (amplify (t ε) (μ ε)) :=
  pairedFamily_of_BMS bmsEstimatesOrder9 bmsEstimatesOrder10

theorem realization :
    ∃ ν : ℝ → Law, (∀ ρ : Mollifier R3, ∃ e > (0:ℝ), ∀ ε ∈ Ioc 0 e,
      Window (scalingDimension ε) ρ (ν ε)) ∧
      ∀ L₀ : ℕ, ∃ L ≥ L₀, Odd L ∧ 3 ≤ L ∧ ∃ e > (0:ℝ), ∀ ε ∈ Ioc 0 e,
        ∃ D : DCutoff, Normalized D (scalingDimension ε) ∧ Reference D L (scalingDimension ε) (ν ε) :=
  theoremUVFamily.realization

end UV
end Flow.FC
end ConformalPhi4
