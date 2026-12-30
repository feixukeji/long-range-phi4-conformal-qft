import ConformalPhi4.Point.MarkExpansion
import ConformalPhi4.Point.Result

/-! §7 nong。在任一已选定的 WardCase 上保留同一 ν、同一试探函数。
先固定红外深度，再缩小 ε，阈值与裸耦合和初始紫外深度无关。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Limit
open Flow Flow.FC Flow.FC.DCutoff BMS Volume Dynamics
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g μ B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g μ C B} {ν : Law}

theorem WardCase.nong (hD : ∃ x, D.g x ≠ 0) (U : PairPlan P) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {g μ C B : ℝ} {A : D.Dynamics P ε}
      {F : Dynamics.Frame A g μ C B} {ν : Law} (_d : WardCase F U ν),
      Point.contrast ν (localTest D) < 0 ∧ NonGaussian ν := by
  obtain ⟨m,_,h⟩ := Point.fourth_depth hD U
  obtain ⟨E,he⟩ := Point.fourth_estimate D U m
  filter_upwards [h E,he] with ε hε he'
  exact fun {_ _ _ _ _ _ _} d => hε d (he' d)

theorem WardCase.result_eventually (hD : ∃ x, D.g x ≠ 0) (U : PairPlan P) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {g μ C B : ℝ} {A : D.Dynamics P ε}
      {F : Dynamics.Frame A g μ C B} {ν : Law} (d : WardCase F U ν),
      Point.FiniteDensities (scalingDimension ε) d.data.vol →
      PointConclusion (scalingDimension ε) ν := by
  filter_upwards [WardCase.nong hD U] with ε hε
  intro g μ C B A F ν d hd
  exact d.result hd (hε d).1

end ConformalPhi4.Limit

namespace ConformalPhi4.Flow.FC
open DCutoff Volume BMS Limit

theorem theoremDNonGaussianFamily_of_BMS (H : BMSEstimates) :
    ∀ D : DCutoff, (∃ x, D.g x ≠ 0) → ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
        let Δ := (3 - ε) / 4
        ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Law),
          0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧
          (∀ g ∈ Ioo g₁ g₂, D.IsLimit Δ g (μc g) L ν) ∧
          DScale Δ ν ∧ DExpWard Δ ν ∧ IsScaleInvariantField Δ ν ∧ NonGaussian ν ∧
          MomentDetermined ν ∧ Point.contrast ν (Dynamics.localTest D) < 0 ∧
          ∀ S, HasPointwiseCorrelations ν S → GloballyConformal Δ S := by
  intro D hn
  obtain ⟨ρ,N,L₀,hL,h⟩ := fixedPointInterval_of_BMS H hn
  refine ⟨L₀,hL,fun L hl ho => ?_⟩
  obtain ⟨P,hP,U,e,he,hs⟩ := h L hl ho
  subst L
  obtain ⟨e',he',ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (WardCase.nong hn U)
  refine ⟨min e e',lt_min he he',fun ε hε => ?_⟩
  obtain ⟨C,B,A,g₁,g₂,μc,ν,hg,hg',hp,_,ha⟩ :=
    hs ε ⟨hε.1,hε.2.trans (min_le_left ..)⟩
  obtain ⟨g₀,h₀⟩ := exists_between hg'
  obtain ⟨F,⟨d⟩⟩ := ha g₀ h₀
  have hε' : ε ∈ Ioc 0 e' := ⟨hε.1,hε.2.trans (min_le_right ..)⟩
  obtain ⟨hd,hw⟩ := d.ward d.blockIdentity
  obtain ⟨hc,hν⟩ := ht hε' d.toWardCase
  refine ⟨g₁,g₂,μc,ν,hg,hg',hp,fun g hgi => ?_,hd,hw,d.invariance,hν,d.determined,hc,
    fun _ h => d.conformal h⟩
  obtain ⟨_,⟨u⟩⟩ := ha g hgi
  exact u.data.isLimit

end ConformalPhi4.Flow.FC
