import ConformalPhi4.Point.NonGaussian
import ConformalPhi4.Point.Estimates

/-! 定理 D 的点关联装配。区间内任意一个裸耦合上的单轨道结论
都适用于同一极限律。 -/
open MeasureTheory Filter Set Topology
namespace ConformalPhi4.Flow.FC
open DCutoff BMS Volume Limit
set_option maxHeartbeats 1400000

/-- 裸矩估计的统一量词。估计中的阶数在 ε 之后选择。 -/
def PointEstimates : Prop :=
  ∀ (D : DCutoff), (∃ x, D.g x ≠ 0) → ∀ {ρ : Mollifier R3} (N : NoiseBasis ρ),
    ∃ L₁ : ℕ, ∀ P : Plan N, L₁ ≤ P.L →
      ∀ U : PairPlan P, ∀ᶠ ε in 𝓝[>] (0:ℝ),
        ∀ {g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
          {ν : Law} (d : PointCase F U ν),
          TrialRoom D P ε → Point.BareBounds d.data

theorem pointEstimates : PointEstimates := by
  intro D _ ρ N
  refine ⟨0,fun P _ U => Eventually.of_forall fun ε => ?_⟩
  intro g μ C B A F ν d
  exact Point.bare_bounds d

theorem PointEstimates.single (h : PointEstimates) (D : DCutoff) (hn : ∃ x, D.g x ≠ 0)
    {ρ : Mollifier R3} (N : NoiseBasis ρ) :
    ∃ L₁ : ℕ, ∀ P : Plan N, L₁ ≤ P.L → ∀ U : PairPlan P, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
        {ν : Law} (_d : PointCase F U ν),
        PointConclusion (scalingDimension ε) ν := by
  obtain ⟨L₁,h₁⟩ := h D hn N
  refine ⟨L₁,fun P hp U => ?_⟩
  filter_upwards [WardCase.result_eventually hn U,h₁ P hp U,trial_room hn P] with ε hε h ht
  intro g μ C B A F ν d
  exact hε d.toWardCase (Point.finite_of_bare d.toWardCase (h d ht))

/-- 保留指定的点轨道，供任意其他极限构造在同一个 d 上使用。 -/
theorem pointCases (D : DCutoff) (hn : ∃ x, D.g x ≠ 0)
    {ρ : Mollifier R3} (N : NoiseBasis ρ) :
    ∃ L₁ : ℕ, ∀ P : Plan N, L₁ ≤ P.L → ∀ U : PairPlan P, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
        {ν : Law}, PointCase F U ν → PointConclusion (scalingDimension ε) ν :=
  pointEstimates.single D hn N

theorem theoremDPointFamily_of_estimates (H : BMSEstimates) (E : PointEstimates) :
    TheoremDPointFamily := by
  intro D hn
  obtain ⟨ρ,N,L₀,hL,h⟩ := fixedPointInterval_of_BMS H hn
  obtain ⟨L₁,h₁⟩ := E.single D hn N
  refine ⟨max L₀ L₁,hL.trans (le_max_left _ _),fun L hl ho => ?_⟩
  obtain ⟨P,hP,U,e,he,hs⟩ := h L ((le_max_left ..).trans hl) ho
  subst L
  obtain ⟨e',he',ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h₁ P ((le_max_right ..).trans hl) U)
  refine ⟨min e e',lt_min he he',fun ε hε => ?_⟩
  obtain ⟨C,B,A,g₁,g₂,μc,ν,hg,hg',hp,_,ha⟩ :=
    hs ε ⟨hε.1,hε.2.trans (min_le_left ..)⟩
  obtain ⟨g₀,h₀⟩ := exists_between hg'
  obtain ⟨F,⟨d⟩⟩ := ha g₀ h₀
  have hε' : ε ∈ Ioc 0 e' := ⟨hε.1,hε.2.trans (min_le_right ..)⟩
  obtain ⟨hd,hw⟩ := d.ward d.blockIdentity
  refine ⟨g₁,g₂,μc,ν,hg,hg',hp,fun g hgi => ?_,hd,hw,ht hε' d⟩
  obtain ⟨_,⟨u⟩⟩ := ha g hgi
  exact u.data.isLimit

/-- §7。共同极限、Ward 恒等式与点关联结论使用同一临界族。 -/
theorem theoremDPointFamily_of_BMS (H : BMSEstimates) : TheoremDPointFamily :=
  theoremDPointFamily_of_estimates H pointEstimates

end ConformalPhi4.Flow.FC
