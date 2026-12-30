import ConformalPhi4.WardFrameGap
import ConformalPhi4.WardFrameChart

/-! One family for the estimates, centered operators, and simultaneous
gap inequalities. The enlarged L threshold uses only the early data. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1200000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε p K₂ C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

def FrameFamily (D : DCutoff) (P : Plan N) (K K₂ J : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ F > (0:ℝ), ∃ E > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
    Gaps P C B ε ∧ P.A*ε ≤ 1 ∧ D.MarkedBound P 10 ε C ∧ D.RestBound P 10 ε B ∧
    UnitsSmall P ε ∧ ShiftReady D P K₂ F E ε ∧ ShiftEstimate D P ε (shiftPrice P K₂ F E) ∧
    ProjectionEstimate D P ε J P.starCost ∧
    EvenEstimate D P ε (evenPrice P.c P.G K) P.starCost ∧
    OddEstimate D P ε (oddPrice P.c P.G K) P.starCost ∧
    ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
      0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
        Nonempty (Dynamics.Frame A g (μc g) C B) ∧ LinearSteps A g (μc g) K K₂ C B ∧ WickColumns A g (μc g) C B ∧
        (∀ n y, Nonempty (ShiftMap A g (μc g) K₂ F E n y)) ∧
        ∀ n m q, ∃! ν, D.IsCut (scalingDimension ε) g (μc g) P.L n m q ν

theorem WickFamily.frame {K J : ℝ} (u : LocalSteps D P K K₂ J)
    (hw : Wide P) (R : WickFamily D P K K₂ J) : FrameFamily D P K K₂ J := by
  obtain ⟨C,hC,B,hB,F,hF,E,hE,ε₀,he,h⟩ := R
  obtain ⟨e,he',hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((wick_ready D u.source).and ((mode_ready P).and (gaps_eventually hw C B)))
  refine ⟨C,hC,B,hB,F,hF,E,hE,min ε₀ e,lt_min he he',fun ε hε => ?_⟩
  obtain ⟨ha,hm,hr,hs,hd,ht,hp,h₂,h₁,A,g₁,g₂,μc,hg,hg',hc⟩ :=
    h ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  obtain ⟨hw',hm',hgap⟩ := hv (show ε ∈ Ioc 0 e from ⟨hε.1,hε.2.trans (min_le_right _ _)⟩)
  refine ⟨hgap,ha,hm,hr,hs,hd,ht,hp,h₂,h₁,A,g₁,g₂,μc,hg,hg',fun g hgg => ?_⟩
  obtain ⟨H,hL,hT⟩ := hc g hgg
  exact ⟨H,H.frame (hw' A) hm' hs u.large hw.small hL,hL,hT⟩

theorem frameFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ FrameFamily D P K K₂ J := by
  obtain ⟨ρ,N,K,hK,K₂,hK₂,J,hJ,κ,κ',c,A,G,Gh,l,hl,h⟩ := wickFamily_of_BMS H hD
  obtain ⟨r,hr⟩ := eventually_atTop.mp
    (scope_large (modePrice N.K₁ K) (oddPrice c G K) (evenPrice c G K))
  refine ⟨ρ,N,K,hK,K₂,hK₂,J,hJ,κ,κ',c,A,G,Gh,max l r,hl.trans (le_max_left _ _),fun L hL ho => ?_⟩
  obtain ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,u,R⟩ := h L ((le_max_left _ _).trans hL) ho
  have hw : Wide P := by
    unfold Wide
    rw [hP,u.main,hc,hG]
    exact hr L ((le_max_right _ _).trans hL)
  exact ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,u,hw,R.frame u hw⟩

end
end ConformalPhi4.Flow.FC.DCutoff
