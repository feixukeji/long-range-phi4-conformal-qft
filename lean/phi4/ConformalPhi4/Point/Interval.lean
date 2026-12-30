import ConformalPhi4.Point.Amplitude
import ConformalPhi4.Point.Family

/-! 保留同一 Plan、同一临界轨道上的中心振幅和移动点估计参数。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Limit
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g μ C B : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g μ C B} {ν : Law}
set_option maxHeartbeats 2400000

structure PointCase (F : Dynamics.Frame A g μ C B) (U : PairPlan P) (ν : Law)
    extends WardCase F U ν where
  wide : PointWide P
  gap : PointGap P C B ε
  gaps : Gaps P C B ε
  region : RegionSmall P B ε
  amplitude : CenterAmplitude A g μ
  testSample : ∃ R M a : ℝ, Initial.Probe D P p R M a ∧ ∃ r : ℕ, R+2 ≤ (r:ℝ) ∧
    Nonempty (F.Samples r p hp a (Frame.chartPrice D U C p))

def PointInterval (D : DCutoff) (P : Plan N) (ε : ℝ) :=
  ∃ (U : PairPlan P) (C B : ℝ) (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Law),
    0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧ Abstract.HasExp ν ∧
      ∀ g ∈ Ioo g₁ g₂, ∃ F : Dynamics.Frame A g (μc g) C B, Nonempty (PointCase F U ν)

def FixedPointInterval (D : DCutoff) {P : Plan N} (U : PairPlan P) (ε : ℝ) :=
  ∃ (C B : ℝ) (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Law),
    0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧ Abstract.HasExp ν ∧
      ∀ g ∈ Ioo g₁ g₂, ∃ F : Dynamics.Frame A g (μc g) C B, Nonempty (PointCase F U ν)

theorem fixedPointInterval_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ ∃ U : PairPlan P, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, FixedPointInterval D U ε := by
  obtain ⟨ρ,N,K,_,K₂,_,J,_,L₀,hL,h⟩ := jointFamily_of_BMS H hD
  refine ⟨ρ,N,L₀,hL,fun L hl ho => ?_⟩
  obtain ⟨P,hP,_,_,_,_,_,wide,U,C,hC,B,hB,f,S,M,a,Hf,r,l,hr,hl',e,he,hp⟩ := h L hl ho
  obtain ⟨e',he',hm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Frame.mass_eventually D C U Hf hr hl')
  refine ⟨P,hP,U,min e e',lt_min he he',fun ε hε => ?_⟩
  obtain ⟨ht,reg,gap,gaps,_,_,_,_,A,g₁,g₂,μc,hg,hg',ha⟩ :=
    hp ε ⟨hε.1,hε.2.trans (min_le_left ..)⟩
  have hshort : ε ∈ Ioc 0 e' := ⟨hε.1,hε.2.trans (min_le_right ..)⟩
  obtain ⟨g₀,h₀⟩ := exists_between hg'
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,ν,hν,heν,hcommon⟩,_⟩ := ha g₀ h₀
  refine ⟨C,B,A,g₁,g₂,μc,ν,hg,hg',hν,heν,fun g hgi => ?_⟩
  obtain ⟨_,_,F,ctx,mobile,floor,⟨ready,b₁,b₂,_⟩,law,⟨s⟩,⟨lin,_⟩,cal⟩ := ha g hgi
  have hg₀ := hg.trans hgi.1
  obtain ⟨d⟩ := hcommon g (μc g) F.critical hg₀
  let w : WardCase F U ν := ⟨hD,hg₀,b₁,b₂,ready,ctx,mobile,floor,lin,law,d,f,
    Hf.test.compact,cal,hm hshort ht ctx floor lin law⟩
  exact ⟨F,⟨⟨w,wide,gap,gaps,reg,center_amplitude ready hg₀ ctx d floor lin law Hf hr s gaps,
    ⟨S,M,a,Hf,r,hr,⟨s⟩⟩⟩⟩⟩

theorem pointInterval_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, PointInterval D P ε := by
  obtain ⟨ρ,N,L₀,h₀,h⟩ := fixedPointInterval_of_BMS H hD
  refine ⟨ρ,N,L₀,h₀,fun L hl ho => ?_⟩
  obtain ⟨P,hP,U,e,he,hU⟩ := h L hl ho
  exact ⟨P,hP,e,he,fun ε hε => ⟨U,hU ε hε⟩⟩

end ConformalPhi4.Limit
