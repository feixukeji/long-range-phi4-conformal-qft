import ConformalPhi4.BMS.Contours

/-! 两条辅助路径的喷射整性。直接复用轮廓估计中的可积输入。 -/
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling MeasureTheory

theorem path_jets_uniform {n σ : ℕ} {K₁ A κ κ' : ℝ} (hn : 9 ≤ n) (hs : 4 ≤ σ)
    (h₁ : 0 < K₁) (ha : 0 < A) (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ)
    (hb : 10*κ ≤ GaussianSquare.budget K₁ σ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ cmin : ℝ, 0 < cmin → ∃ L₀ : ℕ, 180 ≤ L₀ ∧
    ∀ (L : ℕ) (ho : Odd L), L₀ ≤ L → ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ {ε d c δ η : ℝ} {hσ : 2 ≤ σ}, c ∈ Set.Icc cmin c₀ →
    ε ∈ Set.Ioc (0:ℝ) (1/5) → (L:ℝ)^ε ≤ 2 → d ∈ Set.Ioc (0:ℝ) d₀ →
    δ ∈ Set.Icc (0:ℝ) (1/6) → η ∈ Set.Icc (0:ℝ) (3/16) →
    ∀ (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D) (u : StepInput σ hσ),
    InStepRange n L A A κ c ε d δ η u → ∀ Z, IsPoly L 1 Z →
    EntireJet n (fun z => path L ho ε D.cov M.P u z Z) ∧
    EntireJet n (fun z => path L ho ε D.cov M.P (bareR u) z Z) := by
  obtain ⟨c₀,hc₀,h⟩ := setup_uniform hn hs h₁ ha hk hk' hb
  refine ⟨c₀,hc₀,fun cmin hc => ⟨180,le_rfl,?_⟩⟩
  intro L ho hl
  obtain ⟨_,_,_,_,_,_,_,d₀,hd₀,H⟩ := h cmin hc L ho hl 1
  obtain ⟨K,J,T⟩ := costs_exists hs ho.pos hk hk'
  refine ⟨d₀,hd₀,?_⟩
  intro ε d c δ η hσ hcc he hLe hd hδ hη D M u hu Z hZ
  have S := H hcc he hLe hd hδ hη D M u hu
  exact ⟨S.entire T ho hZ,S.bare.entire T ho hZ⟩

end ConformalPhi4.BMS.Order.Interpolation
