import ConformalPhi4.WardBulkAssembly

/-! The local sample, column, contact and bulk estimates on the same
interval of autonomous critical couplings. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1600000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ J C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

def Dynamics.Frame.BulkData (F : Dynamics.Frame A g m C B) : Prop :=
  ∃ lin : Frame.LinearRead A g m, ∃ b : Abstract.Bulk A.Stable ε (bulkRate P) (bulkError P ε) F.canonicalJ,
    b.T = F.critical.tangent ∧ b.init = initialTangent F.critical F.small ∧
    b.mark = F.blockResponse lin ∧
    0 ≤ bulkDrift P ε ∧ A.S.rg.nonmass (Dichotomy.e A.Stable) = 0 ∧
    bulkDrift P ε + bulkDrift P ε ≤ bulkDrift P ε * bulkRate P ∧
    ∀ i x, ‖x.2‖ ≤ |x.1| → A.S.rg.nonmass (b.T i x) ≤ A.S.rg.nonmass x + bulkDrift P ε*|x.1|

def BulkFamily (D : DCutoff) (P : Plan N) (K K₂ J : ℝ) (R : OrbitConditions D N)
    (price : PairPlan P → ℝ → Initial.Test → ℝ) : Prop :=
  ∃ U : PairPlan P, ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ f : Initial.Test, ∃ S M a : ℝ,
  ∃ H : Initial.Probe D P f S M a, ∃ r l : ℕ, S+2 ≤ (r:ℝ) ∧
  Frame.Allowance D U C S M (mass (f ∘ euclid)) a r l ∧
  ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
    Frame.ReadyToSample D U S M (mass (f ∘ euclid)) a (price U C f) ε l ∧
    RegionSmall P B ε ∧ PointGap P C B ε ∧ Gaps P C B ε ∧ D.RestBound P 10 ε B ∧
    ProjectionEstimate D P ε J P.starCost ∧
    EvenEstimate D P ε (evenPrice P.c P.G K) P.starCost ∧
    OddEstimate D P ε (oddPrice P.c P.G K) P.starCost ∧
    ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
      0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂,
        LinearSteps A g (μc g) K K₂ C B ∧ WickColumns A g (μc g) C B ∧
        ∃ F : Dynamics.Frame A g (μc g) C B, F.Context U ∧ Frame.MobileLaws A g (μc g) ∧ Frame.MobileFloor A g (μc g) ∧
          R A g (μc g) ∧ Frame.ProbeLaw A g (μc g) ∧
          Nonempty (F.Samples r f H.test.compact a (price U C f)) ∧ F.BulkData

theorem SampleFamily.with_bulk {R : OrbitConditions D N} {price : PairPlan P → ℝ → Initial.Test → ℝ}
    (h : SampleFamily D P K K₂ J R price)
    (lin : ∀ {ε C B : ℝ} {U : PairPlan P} {A : D.Dynamics P ε} {g m : ℝ}
      {F : Dynamics.Frame A g m C B}, F.Context U → R A g m → Frame.LinearRead A g m) :
    BulkFamily D P K K₂ J R price := by
  obtain ⟨U,C,hC,B,hB,f,S,M,a,H,r,l,hr,hl,e,he,h⟩ := h
  refine ⟨U,C,hC,B,hB,f,S,M,a,H,r,l,hr,hl,e,he,fun ε hε => ?_⟩
  obtain ⟨ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,g₁,g₂,μc,hg,hg',ha⟩ := h ε hε
  refine ⟨ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,g₁,g₂,μc,hg,hg',fun g hb => ?_⟩
  obtain ⟨hm,hw,F,G,hmob,hfloor,hR,hL,hs⟩ := ha g hb
  have hlin : Frame.LinearRead A g (μc g) := lin G hR
  exact ⟨hm,hw,F,G,hmob,hfloor,hR,hL,hs,hlin,G.bulk hfloor hlin,rfl,rfl,rfl,G.mass_drift hfloor hlin⟩

end
end ConformalPhi4.Flow.FC.DCutoff
