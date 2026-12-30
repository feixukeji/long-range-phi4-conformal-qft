import ConformalPhi4.WardJointFamily
import ConformalPhi4.WardMassCalibration
import ConformalPhi4.TheoremDZero

/-! One choice of Plan, Dynamics, bare interval and limiting law.
The block comparison need only be used at a single point in the interval. -/
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g μ B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g μ C B} {ν : Law}

structure WardCase (F : Dynamics.Frame A g μ C B) (U : PairPlan P) (ν : Law) where
  nonzero : ∃ x, D.g x ≠ 0
  positive : 0 < g
  boosted : Boosted P 27
  boosted' : Boosted P 81
  ready : ResponseReady D N A g μ
  ctx : F.Context U
  mobile : Frame.MobileLaws A g μ
  floor : Frame.MobileFloor A g μ
  lin : Frame.LinearRead A g μ
  probe : Frame.ProbeLaw A g μ
  data : LimitData A g μ ν
  p : Test
  hp : HasCompactSupport p
  calibrated : F.Calibrated p hp
  mass : MassCalibration ctx floor lin

theorem WardCase.ward (d : WardCase F U ν) (h : BlockIdentity F d.data.gaussian) :
    DScale (scalingDimension ε) ν ∧ DExpWard (scalingDimension ε) ν :=
  d.data.ward_of_bulk d.ready d.positive d.ctx d.floor d.lin h d.mass d.calibrated

def WardInterval (D : DCutoff) (P : Plan N) (ε : ℝ) :=
  ∃ (U : PairPlan P) (C B : ℝ) (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Law),
    0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧ Abstract.HasExp ν ∧
      ∀ g ∈ Ioo g₁ g₂, ∃ F : Dynamics.Frame A g (μc g) C B, Nonempty (WardCase F U ν)

theorem wardInterval_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, WardInterval D P ε := by
  obtain ⟨ρ,N,K,_,K₂,_,J,_,L₀,hL,h⟩ := jointFamily_of_BMS H hD
  refine ⟨ρ,N,L₀,hL,fun L hl ho => ?_⟩
  obtain ⟨P,hP,_,_,_,_,_,_,U,C,hC,B,hB,f,S,M,a,Hf,r,l,hr,hl',e,he,hp⟩ := h L hl ho
  obtain ⟨e',he',hm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Frame.mass_eventually D C U Hf hr hl')
  refine ⟨P,hP,min e e',lt_min he he',fun ε hε => ?_⟩
  obtain ⟨ht,_,_,_,_,_,_,_,A,g₁,g₂,μc,hg,hg',ha⟩ :=
    hp ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have hshort : ε ∈ Ioc 0 e' := ⟨hε.1,hε.2.trans (min_le_right _ _)⟩
  obtain ⟨g₀,h₀⟩ := exists_between hg'
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,ν,hν,heν,hcommon⟩,_⟩ := ha g₀ h₀
  refine ⟨U,C,B,A,g₁,g₂,μc,ν,hg,hg',hν,heν,fun g hgi => ?_⟩
  obtain ⟨_,_,F,ctx,mobile,floor,⟨ready,b₁,b₂,_⟩,law,_,⟨lin,_⟩,cal⟩ := ha g hgi
  have hg₀ := hg.trans hgi.1
  obtain ⟨d⟩ := hcommon g (μc g) F.critical hg₀
  exact ⟨F,⟨⟨hD,hg₀,b₁,b₂,ready,ctx,mobile,floor,lin,law,d,f,Hf.test.compact,cal,
    hm hshort ht ctx floor lin law⟩⟩⟩

end
end ConformalPhi4.Limit

namespace ConformalPhi4.Flow.FC
open DCutoff Volume BMS Limit
set_option maxHeartbeats 1600000

theorem theoremDWardFamily_of_block (H : BMSEstimates)
    (comparison : ∀ {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
      {ε g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
      {U : PairPlan P} {ν : Law} (d : WardCase F U ν), BlockIdentity F d.data.gaussian) :
    TheoremDWardFamily := by
  intro D
  by_cases hn : ∃ x, D.g x ≠ 0
  · obtain ⟨ρ,N,L₀,hL,h⟩ := wardInterval_of_BMS H hn
    refine ⟨L₀,hL,fun L hl ho => ?_⟩
    obtain ⟨P,hP,e,he,hs⟩ := h L hl ho
    subst L
    refine ⟨e,he,fun ε hε => ?_⟩
    obtain ⟨U,C,B,A,g₁,g₂,μc,ν,hg,hg',hp,_,ha⟩ := hs ε hε
    obtain ⟨g₀,h₀⟩ := exists_between hg'
    obtain ⟨F,⟨d⟩⟩ := ha g₀ h₀
    refine ⟨g₁,g₂,μc,ν,hg,hg',hp,fun g hgi => ?_,d.ward (comparison d)⟩
    obtain ⟨_,⟨u⟩⟩ := ha g hgi
    exact u.data.isLimit
  exact wardFamily_zero (fun x => Classical.byContradiction fun hx => hn ⟨x,hx⟩)

end ConformalPhi4.Flow.FC
