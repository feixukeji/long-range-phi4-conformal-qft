import ConformalPhi4.BMS.AnalyticFluctuation

/-! 附录 A 的复直线结论。值的全纯性直接由有限和及涨落积分得到。
从场范数的统一上界和已知的实场可微性传至各阶方向导数。 -/
open MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {n σ L : ℕ} {hσ : 2 ≤ σ}
    {K₁ K Kᵥ C A κ κ' c G ε d δ η : ℝ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}

theorem step_analytic (hn : 9 ≤ n) (hs : 4 ≤ σ) (hl : Odd L)
    (h₁ : 0 < K₁) (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ)
    (hb : 10*κ ≤ GaussianSquare.budget K₁ σ)
    (ha : 0 < A) (hC : 0 < C) (hc : 0 < c) (hd : d ∈ Set.Ioc (0:ℝ) 1) (he : 0 < ε)
    (H : LocalEstimates n K₁ K Kᵥ C A κ κ' c (1/8) G σ L hσ ε d 0 D M)
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (u v : StepInput σ hσ) (w : WeightedKernels) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) :
    let U := interior {z : ℂ | InStepRange n L A A κ c ε d δ η (affineInput u v z)}
    let out := fun z => concreteStep L hl (scalingDimension ε) D.cov M.P id w (affineInput u v z)
    (∀ z ∈ U, globalFieldNorm n L 1 0 (activityRadius c d) κ (out z).R ≤ B) →
    (∀ z ∈ U, ∀ X, IsPoly L 1 X → ContDiff ℝ n ((out z).R X)) →
    AnalyticOnNhd ℂ (fun z => (out z).g) U ∧ AnalyticOnNhd ℂ (fun z => (out z).m) U ∧
    ∀ X, IsPoly L 1 X → ∀ (φ : Field σ hσ X) (j : ℕ), j ≤ n →
      ∀ f : Fin j → Field σ hσ X,
        AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ j ((out z).R X) φ f) U := by
  intro U out hsize hreg
  have ho : IsOpen U := isOpen_interior
  have hu : ∀ z ∈ U, InStepRange n L A A κ c ε d δ η (affineInput u v z) :=
    fun z hz => show z ∈ {z : ℂ | InStepRange n L A A κ c ε d δ η (affineInput u v z)}
      from interior_subset hz
  obtain ⟨hg,hm⟩ := Line.couplings hn hl.pos hc hd.1 H ho hu hl w
  have hh : 0 < activityRadius c d := mul_pos hc (Real.rpow_pos_of_pos hd.1 _)
  refine ⟨hg,hm,fun X hx => analytic_jet (trace_bound_uniform hs) ho
    (F := fun z => (out z).R X) (κ := κ) hh hB
    (fun z hz => (le_polymerNorm hl.pos le_rfl hx _).trans (hsize z hz))
    (fun z hz => hreg z hz X hx) ?_⟩
  intro φ z hz
  exact ((Line.concrete_diff hn hs hl h₁ hk hk' hb ha hC hc hd he H hδ hδ' ho hu hx φ hz).sub
    (Line.subtract_diff hn hl hc hd.1 H ho hu hs w hx φ hz)).differentiableWithinAt

end
end ConformalPhi4.BMS.Order
