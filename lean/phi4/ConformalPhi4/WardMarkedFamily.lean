import ConformalPhi4.WardBulkBridge

/-! A common choice of the probe and the critical trajectory.
The finite-volume identities for the source remain separate from the
two explicit local readings (point and bulk). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1600000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ J C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics


def Dynamics.Frame.Calibrated (F : Dynamics.Frame A g m C B) (f : Initial.Test)
    (hf : HasCompactSupport f) : Prop :=
  letI := A.centerAdd 1
  letI := A.centerScalar 1
  letI := A.centerAdd (-1)
  letI := A.centerScalar (-1)
  (∃ q : Frame.Track F 0 false, (q.v 0).val.val = Frame.defectMark A g m ∧
    ∃ u : Abstract.EvenInput (A.Center 1 × ℝ × ℝ × A.Center 1) P.L (scalingDimension ε) ε
        (Frame.pointIntegral A g m q.v),
      u.f₁ = f ∧ ∀ (f' : Initial.Test) (hf' : HasCompactSupport f'),
        Abstract.Runs P.L (scalingDimension ε) false u.envelope
          (Frame.atPoint A g m (Frame.chooseBox f' hf').r f' hf' q.v)) ∧
  (Frame.OddIBP A g m f hf →
    ∃ u : Abstract.OddInput (A.Center (-1) × ℝ × A.Center (-1)) P.L (scalingDimension ε) ε,
    ∃ w : ℕ → A.RealV, (∀ i, (w i).val.val =
      Initial.propagate A g m 0 0 (Frame.derivativeData A g m FSp.Δ₀ 0) i) ∧
    ∀ (f' : Initial.Test) (hf' : HasCompactSupport f'),
        Abstract.Runs P.L (scalingDimension ε) true u.orbit
          (Frame.atPoint A g m (Frame.chooseBox f' hf').r f' hf' w))

def MarkedFamily (D : DCutoff) (P : Plan N) (K K₂ J : ℝ) (R : OrbitConditions D N) : Prop :=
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
          R A g (μc g) ∧ Frame.ProbeLaw A g (μc g) ∧
          Nonempty (F.Samples r f H.test.compact a (Frame.chartPrice D U C f)) ∧ F.BulkData ∧
          F.Calibrated f H.test.compact

theorem BulkFamily.marked {R : OrbitConditions D N}
    (h : BulkFamily D P K K₂ J R (Frame.chartPrice D)) : MarkedFamily D P K K₂ J R := by
  obtain ⟨U,C,hC,B,hB,f,S,M,a,H,r,l,hr,hl,e,he,h⟩ := h
  refine ⟨U,C,hC,B,hB,f,S,M,a,H,r,l,hr,hl,e,he,fun ε hε => ?_⟩
  obtain ⟨ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,g₁,g₂,μc,hg,hg',ha⟩ := h ε hε
  refine ⟨ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,g₁,g₂,μc,hg,hg',fun g hb => ?_⟩
  obtain ⟨hm,hw,F,G,hmob,hfloor,hR,hL,hs,hbulk⟩ := ha g hb
  refine ⟨hm,hw,F,G,hmob,hfloor,hR,hL,hs,hbulk,?_⟩
  obtain ⟨samples⟩ := hs
  obtain ⟨lin,_⟩ := hbulk
  exact ⟨G.calibrated_even hfloor lin hL H hr samples h₃ hmob h₁,
    G.calibrated_odd hfloor lin hL H hr samples h₃ hmob h₁⟩

end
end ConformalPhi4.Flow.FC.DCutoff
