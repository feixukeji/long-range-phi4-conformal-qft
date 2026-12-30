import ConformalPhi4.UV.Iterated
import ConformalPhi4.UV.Amplitude
import ConformalPhi4.UV.Target
import ConformalPhi4.Point.Result

/-! 定理 1.1 的总装。先在参考模型上选取 S，最后才引入 ρ。 -/
open MeasureTheory Set Filter Topology
namespace ConformalPhi4.Flow.FC
namespace UV

def Conclusions (Δ : ℝ) (ν : Law) (S : Correlations) : Prop :=
  IsScaleInvariantField Δ ν ∧ NonGaussian ν ∧
  HasPointwiseCorrelations ν S ∧ MomentDetermined ν ∧ GloballyConformal Δ S

theorem main_of_common {ν : ℝ → Law}
    (h : ∃ e > (0 : ℝ), ∀ ε ∈ Ioc 0 e, ∃ S, Conclusions ((3-ε)/4) (ν ε) S)
    (hw : ∀ ρ : Mollifier R3, ∃ e > (0 : ℝ), ∀ ε ∈ Ioc 0 e, Window ((3-ε)/4) ρ (ν ε)) :
    MainStatement := by
  classical
  obtain ⟨e,he,hs⟩ := h
  let S : ℝ → Correlations := fun ε =>
    if hε : ε ∈ Ioc 0 e then (hs ε hε).choose else fun _ _ => 0
  refine ⟨ν,S,fun ρ => ?_⟩
  obtain ⟨a,ha,hρ⟩ := hw ρ
  refine ⟨min e a,lt_min he ha,fun ε hε => ?_⟩
  have h₁ : ε ∈ Ioc 0 e := ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have w := hρ ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩
  obtain ⟨hi,hn,hc,hm,hg⟩ := (hs ε h₁).choose_spec
  rw [show S ε = _ from dif_pos h₁]
  exact ⟨w.conjecture hi hn,hc,hm,hg⟩

end UV

open BMS DCutoff Volume Limit

/-- 点估计的门限可依赖噪声基和方案。点结论使用选取的同一个 d。 -/
def PointCaseConclusions : Prop :=
  ∀ D : DCutoff, (∃ x, D.g x ≠ 0) → ∀ {σ : Mollifier R3} (M : NoiseBasis σ),
    ∃ L₁ : ℕ, ∀ Q : Plan M, L₁ ≤ Q.L → ∀ U : PairPlan Q, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {g m C B : ℝ} {A : D.Dynamics Q ε} {F : Dynamics.Frame A g m C B}
        {ν : Limit.Law}, PointCase F U ν →
          PointConclusion (scalingDimension ε) ν

theorem UV.common_main {D : DCutoff} {t : ℝ → ℝ} {σ : Mollifier R3}
    {M : NoiseBasis σ} {μ : ℝ → UV.Law} (hs : UV.Shape D t) (h : UV.Common D M μ)
    (hw : ∀ ρ : Mollifier R3, ∃ e > (0:ℝ), ∀ ε ∈ Ioc 0 e,
      UV.Window (scalingDimension ε) ρ (UV.amplify (t ε) (μ ε)))
    (hp : PointCaseConclusions) : MainStatement := by
  obtain ⟨l,hl⟩ := hp D hs.nonzero M
  obtain ⟨Q,hq,U,hq'⟩ := h l
  obtain ⟨_,_,_,ht⟩ := hs.amplitude
  refine UV.main_of_common (ν := fun ε => UV.amplify (t ε) (μ ε)) ?_ hw
  apply mem_nhdsGT_iff_exists_Ioc_subset.mp
  filter_upwards [hq',hl Q hq U,Ioc_mem_nhdsGT (show (0:ℝ)<1/5 by norm_num)]
    with ε he hε hr
  obtain ⟨_,hpos,_⟩ := ht ε hr
  have hv := he.reference.normalized Q.odd.pos hpos
  have pp := hv.1
  obtain ⟨A,_,C,B,g,m,F,⟨d⟩⟩ := he
  obtain ⟨hi,hn,_,S,hS,hG,_⟩ := hε d
  exact ⟨UV.rescale (t ε) S,UV.amplitude_invariant _ hi,
    UV.amplitude_nonGaussian hpos hn,UV.rescale_correlations _ hS,
    Determined.momentDetermined hv.2.2.1.1,UV.rescale_conformal _ hG⟩

theorem main_of_parts : PointCaseConclusions → TheoremUVFamily → MainStatement := by
  rintro hp ⟨D,t,σ,M,μ,hs,h,hw⟩
  exact UV.common_main hs h hw hp

theorem main_of_pointCases (hp : ∀ {D : DCutoff} {σ : Mollifier R3}
    {M : NoiseBasis σ} {Q : Plan M} {ε g m C B : ℝ} {A : D.Dynamics Q ε}
    {F : Dynamics.Frame A g m C B} {U : PairPlan Q} {ν : Limit.Law},
    PointCase F U ν → PointConclusion (scalingDimension ε) ν)
    (hu : TheoremUVFamily) : MainStatement :=
  main_of_parts (fun _ _ {_} _ => ⟨0,fun _ _ _ => Eventually.of_forall fun _ => hp⟩) hu

end ConformalPhi4.Flow.FC
