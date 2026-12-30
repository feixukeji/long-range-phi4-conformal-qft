import ConformalPhi4.WardEvenEstimate
import ConformalPhi4.WardOddEstimate

/-! Simultaneous choice for the four rows of Lemma 3.3. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1200000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε p K₂ C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

def RowFamily (D : DCutoff) (P : Plan N) (K K₂ J : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ F > (0:ℝ), ∃ E > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
    P.A*ε ≤ 1 ∧ D.MarkedBound P 10 ε C ∧ D.RestBound P 10 ε B ∧
    UnitsSmall P ε ∧ ShiftReady D P K₂ F E ε ∧ ShiftEstimate D P ε (shiftPrice P K₂ F E) ∧
    ProjectionEstimate D P ε J P.starCost ∧
    EvenEstimate D P ε (evenPrice P.c P.G K) P.starCost ∧
    OddEstimate D P ε (oddPrice P.c P.G K) P.starCost ∧
    ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
      0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
        LinearSteps A g (μc g) K K₂ C B ∧
        (∀ n y, Nonempty (ShiftMap A g (μc g) K₂ F E n y)) ∧
        ∀ n m q, ∃! ν, D.IsCut (scalingDimension ε) g (μc g) P.L n m q ν

theorem LocalSteps.rows {K J : ℝ} (u : LocalSteps D P K K₂ J) (h₂ : 0 < K₂)
    (hD : D.Uniform N) : RowFamily D P K K₂ J := by
  obtain ⟨C,hC,hf⟩ := D.marked_bound u.ten u.fourteen
  obtain ⟨B,hB,hr⟩ := D.rest_bound u.ten u.fourteen
  obtain ⟨F,hF,E,hE,hs⟩ := shift_ready D u.large u.ten h₂ u.doubled
  obtain ⟨ε₀,hε₀,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hD.dynamics P).and (hf.and (hr.and (hs.and ((units_small P).and (vacuum_small P))))))
  refine ⟨C,hC,B,hB,F,hF,E,hE,ε₀,hε₀,fun ε hε => ?_⟩
  obtain ⟨⟨A⟩,h₁,h₂',h₃,h₄,ha,hv⟩ := h hε
  have hJ : projectionPrice P.G P.K₀ = J := u.main.symm ▸ u.price
  obtain ⟨g₁,g₂,μc,hg₁,hg₂,hc⟩ := A.interval
  refine ⟨ha,h₁,h₂',h₄,h₃,h₃.estimate,hJ ▸ projection_at u.large ha hv,
    by rw [← u.main]; exact even_at u.large ha hv,
    by rw [← u.main]; exact odd_at u.large ha hv,
    A,g₁,g₂,μc,hg₁,hg₂,fun g hg => ?_⟩
  obtain ⟨_,_,hG⟩ := h₃.2.2.2.2.2.2.2 A
  have hcrit := hc g hg
  exact ⟨hcrit,hcrit.linear_steps u.large ha u.main h₂ hG hC hB h₁ h₂',
    h₃.operator hcrit,D.existsUnique_cut _ P.odd.pos (hg₁.trans hg.1) _⟩

theorem rowsFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ RowFamily D P K K₂ J := by
  obtain ⟨ρ,N,hu⟩ := uniform hD
  obtain ⟨K,hK,K₂,hK₂,_,_,κ,κ',c,A,G,Gh,hp⟩ := ward_plans_projection 10 H N
  obtain ⟨l,hl⟩ := eventually_atTop.mp (hp.and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ((4096:ℝ)^9))))
  refine ⟨ρ,N,K,hK,K₂,hK₂,projectionPrice G K,projectionPrice_pos G hK,κ,κ',c,A,G,Gh,
    max l 3,le_max_right _ _,fun L hL ho => ?_⟩
  obtain ⟨hplan,hlarge⟩ := hl L ((le_max_left _ _).trans hL)
  obtain ⟨P,hP,ha,hb,hc,hA,hg,hg',hs,hr,ht,hPK,hd,hp,hq,_⟩ := hplan ho
  have hbig : (4096:ℝ)^9 ≤ P.L := by rw [hP]; exact hlarge
  have hr' := projection_estimate D hbig
  rw [hg,hPK] at hr'
  have u : LocalSteps D P K K₂ (projectionPrice G K) :=
    ⟨hbig,hPK,by rw [hg],hp,hq,hd,hs,hr,ht,shift_estimate D hbig hp hK₂ hd,hr'⟩
  exact ⟨P,hP,ha,hb,hc,hA,hg,hg',u,u.rows hK₂ hu⟩

end
end ConformalPhi4.Flow.FC.DCutoff

