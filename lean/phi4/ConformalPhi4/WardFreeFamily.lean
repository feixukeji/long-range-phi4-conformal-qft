import ConformalPhi4.WardMirrorMaps

/-! Lemma 3.1, source-free part, on one family of actual critical trajectories. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1200000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε p K₂ C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

theorem freeFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ),
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.K₀ = K ∧ (4096:ℝ)^9 ≤ P.L ∧
        P.atWeight 10 ∧ P.atWeight (10+4) ∧ P.doubleAt (10+4) K₂ ∧
        ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ F > (0:ℝ), ∃ E > (0:ℝ),
          ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
          P.A*ε ≤ 1 ∧ D.MarkedBound P 10 ε C ∧ D.RestBound P 10 ε B ∧
          UnitsSmall P ε ∧ ShiftReady D P K₂ F E ε ∧ ShiftEstimate D P ε (shiftPrice P K₂ F E) ∧
          ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
            0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
              LinearSteps A g (μc g) K K₂ C B ∧
              (∀ n y, Nonempty (ShiftMap A g (μc g) K₂ F E n y)) ∧
              ∀ n m q, ∃! ν, D.IsCut (scalingDimension ε) g (μc g) L n m q ν := by
  obtain ⟨ρ,N,K,hK,K₂,hK₂,l,hl,h⟩ := operatorFamily_of_BMS H hD
  obtain ⟨j,hj⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ((4096:ℝ)^9)))
  refine ⟨ρ,N,K,hK,K₂,hK₂,max l j,hl.trans (le_max_left _ _),fun L hL ho => ?_⟩
  obtain ⟨P,hP,hPK,hp,hq,hd,C,hC,B,hB,e,he,h₁⟩ := h L ((le_max_left _ _).trans hL) ho
  have hbig : (4096:ℝ)^9 ≤ P.L := by rw [hP]; exact hj L ((le_max_right _ _).trans hL)
  obtain ⟨F,hF,E,hE,h₂⟩ := shift_ready D hbig hp hK₂ hd
  obtain ⟨δ,hδ,h₃⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((units_small P).and h₂)
  refine ⟨P,hP,hPK,hbig,hp,hq,hd,C,hC,B,hB,F,hF,E,hE,min e δ,lt_min he hδ,fun ε hε => ?_⟩
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp hε.2
  obtain ⟨hu,hr⟩ := h₃ ⟨hε.1,h₅⟩
  obtain ⟨ha,hf,hs,A,g₁,g₂,μc,hg₁,hg₂,hc⟩ := h₁ ε ⟨hε.1,h₄⟩
  refine ⟨ha,hf,hs,hu,hr,hr.estimate,A,g₁,g₂,μc,hg₁,hg₂,fun g hg => ?_⟩
  obtain ⟨hcrit,hm,hcut⟩ := hc g hg
  exact ⟨hcrit,hm,hr.operator hcrit,hcut⟩

end
end ConformalPhi4.Flow.FC.DCutoff
