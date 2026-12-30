import ConformalPhi4.Point.Removal
import ConformalPhi4.Point.Depth

/-! §7 在单个临界轨道上装配。所有输入和输出都使用 d 已有的 ν。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
open Flow Flow.FC Flow.FC.DCutoff BMS Volume Dynamics
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g μ B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g μ C B} {ν : Law}

def PointConclusion (Δ : ℝ) (ν : Law) : Prop :=
  IsScaleInvariantField Δ ν ∧ NonGaussian ν ∧ MomentDetermined ν ∧
    ∃ S, HasPointwiseCorrelations ν S ∧ GloballyConformal Δ S ∧ NearestNeighborBound Δ S

theorem WardCase.nonGaussian (d : WardCase F U ν) {f : Test}
    (hc : Point.contrast ν f < 0) : NonGaussian ν :=
  Point.nonGaussian_of_contrast d.even hc

theorem WardCase.result (d : WardCase F U ν)
    (hd : Point.FiniteDensities (scalingDimension ε) d.data.vol)
    {f : Test} (hc : Point.contrast ν f < 0) :
    PointConclusion (scalingDimension ε) ν :=
  ⟨d.invariance,d.nonGaussian hc,d.determined,d.points hd⟩

theorem PointCase.result_of_expansion (d : PointCase F U ν)
    (hd : Point.FiniteDensities (scalingDimension ε) d.data.vol)
    {m : ℕ} (hm : 1 ≤ m) {E T : ℝ}
    (e : Point.Expansion A g μ d.data.vol m E)
    (tail : Point.Tail D ε d.data.vol m T)
    (small : 10 * (E*ε + T) < quarticFloor D N) :
    PointConclusion (scalingDimension ε) ν :=
  d.result hd (Point.negative_contrast d.data.moments F.critical hm e tail small)

/-- 红外深度取决于尾界常数。固定该深度后才需要知道一阶余项的常数 E。 -/
theorem PointCase.fixed_depth (hD : ∃ x, D.g x ≠ 0) (P : Plan N) (T K : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ E : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
        {U : PairPlan P} {ν : Law} (d : PointCase F U ν),
        Point.FiniteDensities (scalingDimension ε) d.data.vol →
        Point.BracketSmall D P ε d.data.vol K → Point.BracketTail D P ε d.data.vol T r →
        Point.BracketExpansion A g μ d.data.vol m E → PointConclusion (scalingDimension ε) ν := by
  obtain ⟨m,hm,h⟩ := Point.choose_depth hD P T K hr hr'
  refine ⟨m,hm,fun E => ?_⟩
  filter_upwards [h E] with ε he
  intro g μ C B A F U ν d hd hs ht hE
  exact d.result hd (he d hs ht hE).1

end ConformalPhi4.Limit
