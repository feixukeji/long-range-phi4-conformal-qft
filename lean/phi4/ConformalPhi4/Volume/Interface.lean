import ConformalPhi4.Volume.InsertionFormula

/-! All three clauses of the common interface. Only the two boosted
local estimates are needed beyond the data of the Plan itself. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε}

theorem limit_input (h₁ : Boosted P 27) (h₂ : Boosted P 81) (D : DCutoff) :
    Limit.Input D P := by
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), P.A*e ≤ P.cL := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos P.clp P.Ap))] with e he
    rw [mul_comm]; exact (le_div_iff₀ P.Ap).mp (le_of_lt he)
  have hu := (markRoom_eventually h₁ h₂ D).and ((terminal_eventually h₁ D).and ht)
  exact ⟨hu.mono fun _ h => single_formula h.1 h.2.1 h.2.2,
    hu.mono fun _ h => insertion_formula h.1 h.2.1 h.2.2,terminal_family h₁ D⟩

theorem limit_input_of_BMS (H : BMSEstimates) (N : NoiseBasis ρ) :
    ∃ K₃ > 0, ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧
      P.atWeight 10 ∧ P.atWeight 14 ∧ Boosted P 27 ∧ Boosted P 81 ∧
      (∀ D : DCutoff, Limit.Input D P) ∧
      ∃ CL₃ G₃ : ℝ, ∃ e₃ > 0, ∀ ε ∈ Set.Ioc 0 e₃, ∀ g ∈ Set.Ioc 0 (P.A*ε),
        ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
        LocalEstimates N.K₁ K₃ P.Kv CL₃ P.A (P.κ/2) (P.κ'/2) P.c (1/8) G₃
          6 P.L (by decide) ε g 0 D M := by
  obtain ⟨K,hK,hu⟩ := periodic_plans H N
  refine ⟨K,hK,?_⟩
  filter_upwards [hu] with L hl ho
  obtain ⟨P,hL,h₁,h₂,h₃,h₄,h₅⟩ := hl ho
  exact ⟨P,hL,h₁,h₂,h₃,h₄,limit_input h₃ h₄,h₅⟩

end
end ConformalPhi4.Volume
