import ConformalPhi4.WardWickColumn

/-! A simultaneous family of all four contractions and the three
normalized Wick columns. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1200000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε p K₂ C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics BMS.Wick

def WickColumns (A : D.Dynamics P ε) (g m C B : ℝ) : Prop :=
  ∀ k : ℕ, ∀ y : Blk, y.lev = 0 → ∀ z : E3, z ∈ cube y.pos → ∀ j : Power,
  ∃ (v : A.V y) (w : A.V (parentMark P.L y)),
    v.val = wickData A g m k y z j ∧
    w.val = wickData A g m (k+1) (parentMark P.L y) ((P.L:ℝ)⁻¹ • z) j ∧
    ε * Anchored.size v ≤ vectorH P j ∧ Anchored.starNorm v ≤ vectorT P ∧
    ∀ E : Operators A g m C B k y,
      A.combined (E.free v - rate P.L ε j • w) ≤ columnPrice P C B j * ε

theorem Dynamics.Critical.wick_columns (H : A.Critical g m) (hr : A.WickReady) :
    WickColumns A g m C B := by
  intro k y hy z hz j
  have h₀ : (P.L:ℝ)⁻¹ • z ∈ cube (parentMark P.L y).pos :=
    shrink_cube P.odd y ⟨_,hz,rfl⟩
  obtain ⟨v,hv,hf,ht⟩ := H.wick_input hr.2.2 j hy hz k
  obtain ⟨w,hw,hf',_⟩ := H.wick_input hr.2.2 j (y := parentMark P.L y) rfl h₀ (k+1)
  exact ⟨v,w,hv,hw,hf,ht,fun E => H.wick_column j hy hz E hv hw hr hf ht hf'⟩

def WickFamily (D : DCutoff) (P : Plan N) (K K₂ J : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ F > (0:ℝ), ∃ E > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
    P.A*ε ≤ 1 ∧ D.MarkedBound P 10 ε C ∧ D.RestBound P 10 ε B ∧
    UnitsSmall P ε ∧ ShiftReady D P K₂ F E ε ∧ ShiftEstimate D P ε (shiftPrice P K₂ F E) ∧
    ProjectionEstimate D P ε J P.starCost ∧
    EvenEstimate D P ε (evenPrice P.c P.G K) P.starCost ∧
    OddEstimate D P ε (oddPrice P.c P.G K) P.starCost ∧
    ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
      0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
        LinearSteps A g (μc g) K K₂ C B ∧ WickColumns A g (μc g) C B ∧
        (∀ n y, Nonempty (ShiftMap A g (μc g) K₂ F E n y)) ∧
        ∀ n m q, ∃! ν, D.IsCut (scalingDimension ε) g (μc g) P.L n m q ν

theorem RowFamily.wick {K J : ℝ} (u : LocalSteps D P K K₂ J)
    (R : RowFamily D P K K₂ J) : WickFamily D P K K₂ J := by
  obtain ⟨C,hC,B,hB,F,hF,E,hE,ε₀,he,h⟩ := R
  obtain ⟨e,he',hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (wick_ready D u.source)
  refine ⟨C,hC,B,hB,F,hF,E,hE,min ε₀ e,lt_min he he',fun ε hε => ?_⟩
  obtain ⟨ha,hm,hr,hs,hd,ht,hp,h₂,h₁,A,g₁,g₂,μc,hg,hg',hc⟩ :=
    h ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  refine ⟨ha,hm,hr,hs,hd,ht,hp,h₂,h₁,A,g₁,g₂,μc,hg,hg',fun g hgg => ?_⟩
  obtain ⟨H,hL,hT⟩ := hc g hgg
  exact ⟨H,hL,H.wick_columns (hv (show ε ∈ Ioc 0 e from
    ⟨hε.1,hε.2.trans (min_le_right _ _)⟩) A),hT⟩

theorem wickFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ WickFamily D P K K₂ J := by
  obtain ⟨ρ,N,K,hK,K₂,hK₂,J,hJ,κ,κ',c,A,G,Gh,l,hl,h⟩ := rowsFamily_of_BMS H hD
  refine ⟨ρ,N,K,hK,K₂,hK₂,J,hJ,κ,κ',c,A,G,Gh,l,hl,fun L hL ho => ?_⟩
  obtain ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,u,R⟩ := h L hL ho
  exact ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,u,R.wick u⟩

end
end ConformalPhi4.Flow.FC.DCutoff
