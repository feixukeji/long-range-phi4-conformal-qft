import ConformalPhi4.WardLocalAssembly
import ConformalPhi4.WardNeutralRate

/-! The extra room for projection relative to a freely propagated
unit is obtained before choosing either cutoff or any test. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1200000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε p K₂ C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

def NeutralFamily (D : DCutoff) (P : Plan N) (K K₂ J : ℝ) : Prop :=
  ∃ U : PairPlan P, ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ F > (0:ℝ), ∃ E > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
    Frame.Room P B ε ∧ U.Ready D ε ∧ U.src.Small ε ∧ EndPoint.Small P ε ∧
    SmallScalar P B ε ∧ Gaps P C B ε ∧ P.A*ε ≤ 1 ∧ D.MarkedBound P 10 ε C ∧ D.RestBound P 10 ε B ∧
    UnitsSmall P ε ∧ ShiftReady D P K₂ F E ε ∧ ShiftEstimate D P ε (shiftPrice P K₂ F E) ∧
    ProjectionEstimate D P ε J P.starCost ∧
    EvenEstimate D P ε (evenPrice P.c P.G K) P.starCost ∧
    OddEstimate D P ε (oddPrice P.c P.G K) P.starCost ∧
    ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
      0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
        Nonempty (Dynamics.Frame A g (μc g) C B) ∧ LinearSteps A g (μc g) K K₂ C B ∧ WickColumns A g (μc g) C B ∧
        (∀ n y, Nonempty (ShiftMap A g (μc g) K₂ F E n y)) ∧
        ∀ n m q, ∃! ν, D.IsCut (scalingDimension ε) g (μc g) P.L n m q ν


theorem neutralFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧ MarkInput D P J ∧ Frame.margin P ∧ NeutralFamily D P K K₂ J := by
  obtain ⟨ρ,N,K,hK,K₂,hK₂,J,hJ,κ,κ',c,A,G,Gh,l,hl,h⟩ := localFamily_of_BMS H hD
  let W := 5000 * (1 + (1+N.K₁+3*N.K₁^2) * modePrice N.K₁ K)
  have hlim : ∀ᶠ L : ℕ in atTop, W*(2*J) < (L:ℝ)^Abstract.η :=
    ((tendsto_rpow_atTop (by norm_num [Abstract.η] : 0 < Abstract.η)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  obtain ⟨r,hr⟩ := eventually_atTop.mp hlim
  refine ⟨ρ,N,K,hK,K₂,hK₂,J,hJ,κ,κ',c,A,G,Gh,max l r,hl.trans (le_max_left _ _),fun L hL ho => ?_⟩
  obtain ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,u,hw,hu,hm,R⟩ := h L ((le_max_left _ _).trans hL) ho
  have hf : Frame.margin P := by
    unfold Frame.margin Frame.inflation scalarPrice
    rw [hP,u.main,u.price]
    exact hr L ((le_max_right _ _).trans hL)
  obtain ⟨U,C,hC,B,hB,F,hF,E,hE,ε₀,he,h⟩ := R
  obtain ⟨e,he',hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (Frame.room_eventually hf B)
  refine ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,u,hw,hu,hm,hf,U,C,hC,B,hB,F,hF,E,hE,min ε₀ e,
    lt_min he he',fun ε hε => ?_⟩
  exact ⟨hv (show ε ∈ Ioc 0 e from ⟨hε.1,hε.2.trans (min_le_right _ _)⟩),
    h ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩⟩

end
end ConformalPhi4.Flow.FC.DCutoff
