import ConformalPhi4.WardPhysicalInput

/-! Joint physical inputs, with all constants for the three probes
chosen before the admissible interval of epsilon. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1600000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ J C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

def ResponseFamily (D : DCutoff) (P : Plan N) (K K₂ J : ℝ) : Prop :=
  ∃ U : PairPlan P, ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ f : Initial.Test, ∃ S M a : ℝ,
  ∃ H : Initial.Probe D P f S M a, ∃ r l : ℕ, S+2 ≤ (r:ℝ) ∧
  Frame.Allowance D U C S M (mass (f ∘ euclid)) a r l ∧
  ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
    Frame.ReadyToSample D U S M (mass (f ∘ euclid)) a (Frame.chartPrice D U C f) ε l ∧
    RegionSmall P B ε ∧ PointGap P C B ε ∧ Gaps P C B ε ∧ D.RestBound P 10 ε B ∧
    ProjectionEstimate D P ε J P.starCost ∧
    EvenEstimate D P ε (evenPrice P.c P.G K) P.starCost ∧
    OddEstimate D P ε (oddPrice P.c P.G K) P.starCost ∧
    ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
      0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂,
        LinearSteps A g (μc g) K K₂ C B ∧ WickColumns A g (μc g) C B ∧
        ∃ F : Dynamics.Frame A g (μc g) C B, F.Context U ∧ Frame.MobileLaws A g (μc g) ∧ Frame.MobileFloor A g (μc g) ∧
          ResponseReady D N A g (μc g) ∧ Frame.ProbeLaw A g (μc g) ∧
          Nonempty (F.Samples r f H.test.compact a (Frame.chartPrice D U C f)) ∧ F.BulkData ∧
          F.Calibrated f H.test.compact ∧ Limit.PhysicalReadings F f

theorem MarkedFamily.responses (h : MarkedFamily D P K K₂ J (ResponseReady D N)) :
    ResponseFamily D P K K₂ J := by
  obtain ⟨U,C,hC,B,hB,f,S,M,a,H,r,l,hr,hl,e,he,h⟩ := h
  refine ⟨U,C,hC,B,hB,f,S,M,a,H,r,l,hr,hl,e,he,fun ε hε => ?_⟩
  obtain ⟨ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,g₁,g₂,μc,hg,hg',ha⟩ := h ε hε
  refine ⟨ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,g₁,g₂,μc,hg,hg',fun g hb => ?_⟩
  obtain ⟨hm,hw,F,G,hmob,hfloor,hR,hL,hs,hbulk,hcal⟩ := ha g hb
  exact ⟨hm,hw,F,G,hmob,hfloor,hR,hL,hs,hbulk,hcal,
    Limit.physical_readings hR (hg.trans hb.1) G hcal⟩

theorem responseFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧ MarkInput D P J ∧
          Frame.margin P ∧ PointWide P ∧
            ResponseFamily D P K K₂ J := by
  obtain ⟨ρ,N,K,hK,K₂,h₂,J,hJ,κ,κ',c,a,G,Gh,L₀,hL,h⟩ := calibratedFamily_of_BMS H hD
  refine ⟨ρ,N,K,hK,K₂,h₂,J,hJ,κ,κ',c,a,G,Gh,L₀,hL,fun L hl ho => ?_⟩
  obtain ⟨P,hP,h₁,h₂,h₃,h₄,h₅,h₆,t₁,t₂,t₃,t₄,t₅,t₆,S⟩ := h L hl ho
  refine ⟨P,hP,h₁,h₂,h₃,h₄,h₅,h₆,t₁,t₂,t₃,t₄,t₅,t₆,S.responses⟩

end
end ConformalPhi4.Flow.FC.DCutoff
