import ConformalPhi4.WardPointTransition
import ConformalPhi4.WardContactFamily
import ConformalPhi4.WardDefectRuns

/-! A single scale interval for the moving and central bounds and
the canonical contact construction. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1600000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ J C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

def PointFamily (D : DCutoff) (P : Plan N) (K K₂ J : ℝ) : Prop :=
  ∃ U : PairPlan P, ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
    RegionSmall P B ε ∧ PointGap P C B ε ∧ Gaps P C B ε ∧ D.RestBound P 10 ε B ∧
    ProjectionEstimate D P ε J P.starCost ∧
    EvenEstimate D P ε (evenPrice P.c P.G K) P.starCost ∧
    OddEstimate D P ε (oddPrice P.c P.G K) P.starCost ∧
    ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
      0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂,
        LinearSteps A g (μc g) K K₂ C B ∧ WickColumns A g (μc g) C B ∧
        ∃ F : Dynamics.Frame A g (μc g) C B, F.Context U


theorem ContactFamily.points (hc : ContactFamily D P K K₂ J) (hw : Wide P) (hs : LargeScalar P) :
    PointFamily D P K K₂ J := by
  obtain ⟨U,C,hC,B,hB,e,he,h⟩ := hc
  obtain ⟨e',he',h'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((region_small_eventually hs B).and (point_gap_eventually hw C B))
  refine ⟨U,C,hC,B,hB,min e e',lt_min he he',fun ε hε => ?_⟩
  obtain ⟨h₁,h₂⟩ := h' (show ε ∈ Ioc 0 e' from ⟨hε.1,hε.2.trans (min_le_right _ _)⟩)
  exact ⟨h₁,h₂,h ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩⟩

theorem points_of_plans (hD : D.Uniform N) (hk : 0 < K) (hk₂ : 0 < K₂)
    (hp : D.ContactPlans N K K₂) :
    ∃ J > (0:ℝ), ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧ MarkInput D P J ∧
          Frame.margin P ∧ PointWide P ∧ PointFamily D P K K₂ J := by
  obtain ⟨J,hJ,κ,κ',c,A,G,Gh,l,hl,h⟩ := contacts_of_plans hD hk hk₂ hp
  obtain ⟨l',hl'⟩ := eventually_atTop.mp (wide_point_eventually K N)
  refine ⟨J,hJ,κ,κ',c,A,G,Gh,max l l',hl.trans (le_max_left _ _),fun L hL ho => ?_⟩
  obtain ⟨P,hP,ha,hb,hc,hd,he,hf,q,hW,hS,hM,hg,hR⟩ :=
    h L ((le_max_left _ _).trans hL) ho
  exact ⟨P,hP,ha,hb,hc,hd,he,hf,q,hW,hS,hM,hg,
    hl' L ((le_max_right _ _).trans hL) P hP q.main,hR.points hW hS⟩

end
end ConformalPhi4.Flow.FC.DCutoff
