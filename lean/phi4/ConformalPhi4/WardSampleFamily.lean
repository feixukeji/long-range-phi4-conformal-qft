import ConformalPhi4.WardSpectralFamily
import ConformalPhi4.WardProbeThree

/-! Actual samples with a common test, on the same autonomous orbit
as the spectral estimates. The margin multiplier may depend on the
test, the transfer constant and the pair plan. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1600000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ J C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

def SampleFamily (D : DCutoff) (P : Plan N) (K K₂ J : ℝ) (R : OrbitConditions D N)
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
          Nonempty (F.Samples r f H.test.compact a (price U C f))

theorem SpectralFamily.samples {R : OrbitConditions D N} (h : SpectralFamily D P K K₂ J R)
    (hD : ∃ x, D.g x ≠ 0)
    (law : ∀ {ε : ℝ} (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m →
      R A g m → Frame.ProbeLaw A g m)
    (price : PairPlan P → ℝ → Initial.Test → ℝ) :
    SampleFamily D P K K₂ J R price := by
  obtain ⟨U,C,hC,B,hB,e,he,h⟩ := h
  obtain ⟨f,S,M,a,H⟩ := Initial.common_probe hD P
  obtain ⟨r,hr⟩ := exists_nat_ge (S+2)
  obtain ⟨l,hl⟩ := Frame.allowance_exists D U C S M (mass (f ∘ euclid)) r H.pos
  obtain ⟨e',he',h'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Frame.sample_eventually H U (mass (f ∘ euclid)) (price U C f) l)
  refine ⟨U,C,hC,B,hB,f,S,M,a,H,r,l,hr,hl,min e e',lt_min he he',fun ε hε => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,g₁,g₂,μc,hg,hg',ha⟩ :=
    h ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have ht := h' (show ε ∈ Ioc 0 e' from ⟨hε.1,hε.2.trans (min_le_right _ _)⟩)
  refine ⟨ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,g₁,g₂,μc,hg,hg',fun g hb => ?_⟩
  obtain ⟨hm,hw,F,G,hmob,hfloor,hR⟩ := ha g hb
  have hL := law A g _ F.critical hR
  exact ⟨hm,hw,F,G,hmob,hfloor,hR,hL,⟨G.three_samples hfloor hL H hr le_rfl hl ht⟩⟩

end
end ConformalPhi4.Flow.FC.DCutoff
