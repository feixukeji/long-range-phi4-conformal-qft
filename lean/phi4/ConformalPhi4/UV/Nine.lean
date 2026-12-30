import ConformalPhi4.UV.Order

/-! 逐字段核对九阶特例。活动度的两个表示给出同一个函数，
尤其仿射直线解析性的开参数域完全相同。 -/
open MeasureTheory Finset Set
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling
namespace Order
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {X : Finset Blk}
  {K₁ K₀ Kᵥ Cₗ A κ κ' c γ γK ε gbar p cₗ es er η R δ : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}

def nine : Activity 9 σ hσ X ≃ BMS.Activity σ hσ X where
  toFun k := ⟨k.toFun,k.smooth,k.finiteSharp,k.continuousSharp⟩
  invFun k := ⟨k.toFun,k.smooth,k.finiteSharp,k.continuousSharp⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fieldJet_nine (h : ℝ) (K : Field σ hσ X → ℂ) (φ : Field σ hσ X) :
    fieldJet 9 h K φ = BMS.fieldJet h K φ := rfl

theorem range_nine {u : StepInput σ hσ} :
    InStepRange 9 L A R κ c ε gbar δ η u ↔
      BMS.InStepRange L A R κ c ε gbar δ η u := by
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,hr,h₆,h₇⟩
    refine ⟨h₁,h₂,h₃,h₄,fun X hX => ?_,h₆,h₇⟩
    obtain ⟨k,hk⟩ := hr X hX
    exact ⟨nine k,hk⟩
  · rintro ⟨h₁,h₂,h₃,h₄,hr,h₆,h₇⟩
    refine ⟨h₁,h₂,h₃,h₄,fun X hX => ?_,h₆,h₇⟩
    obtain ⟨k,hk⟩ := hr X hX
    exact ⟨nine.symm k,hk⟩

theorem local_nine :
    LocalEstimates 9 K₁ K₀ Kᵥ Cₗ A κ κ' c γ γK σ L hσ ε gbar p D M ↔
      BMS.LocalEstimates K₁ K₀ Kᵥ Cₗ A κ κ' c γ γK σ L hσ ε gbar p D M := by
  constructor
  · intro h
    exact ⟨h.regulator,h.pointwiseFluctuation,h.pointwiseField,h.stability,h.pBound,
      h.qBound,h.vBound,fun i X hx k => h.taylorFluctuation i X hx (nine.symm k),
      fun Z i h₁ h₂ Y h₃ h₄ h₅ k => h.taylorField Z i h₁ h₂ Y h₃ h₄ h₅ (nine.symm k)⟩
  · intro h
    exact ⟨h.regulator,h.pointwiseFluctuation,h.pointwiseField,h.stability,h.pBound,
      h.qBound,h.vBound,fun i X hx k => h.taylorFluctuation i X hx (nine k),
      fun Z i h₁ h₂ Y h₃ h₄ h₅ k => h.taylorField Z i h₁ h₂ Y h₃ h₄ h₅ (nine k)⟩

theorem step_nine :
    StepEstimates 9 K₁ K₀ Cₗ A κ κ' c cₗ es er σ L hσ hL ε gbar p η D M ↔
      BMS.StepEstimates K₁ K₀ Cₗ A κ κ' c cₗ es er σ L hσ hL ε gbar p η D M := by
  constructor
  · intro h
    refine ⟨fun g m hg k u => h.fluctuationBound g m hg
        (fun X ζ => nine.symm (k X ζ)) (fun l ζ => nine.symm (u l ζ)),
      fun g m hg k F₀ F₁ => h.extractionBound g m hg
        (fun X => nine.symm (k X)) F₀ (fun W l => nine.symm (F₁ W l)),
      fun d u hd hd' hu => h.extractionStability d u hd hd' (range_nine.mpr hu),
      fun d u hd hd' hu => h.stepCoefficients d u hd hd' (range_nine.mpr hu),
      fun d u v hd hd' hu => h.stepRemainders d u v hd hd' (range_nine.mpr hu),
      fun d u v hd hd' hu hv => ?_,fun d u v w hd hd' hw => ?_⟩
    · obtain ⟨hr,hs⟩ := h.stepRegularity d u v hd hd' (range_nine.mpr hu) hv
      refine ⟨fun X hx => ?_,hs⟩
      obtain ⟨k,hk⟩ := hr X hx
      exact ⟨nine k,hk⟩
    · simpa only [range_nine] using h.stepAnalytic d u v w hd hd' hw
  · intro h
    refine ⟨fun g m hg k u => h.fluctuationBound g m hg
        (fun X ζ => nine (k X ζ)) (fun l ζ => nine (u l ζ)),
      fun g m hg k F₀ F₁ => h.extractionBound g m hg
        (fun X => nine (k X)) F₀ (fun W l => nine (F₁ W l)),
      fun d u hd hd' hu => h.extractionStability d u hd hd' (range_nine.mp hu),
      fun d u hd hd' hu => h.stepCoefficients d u hd hd' (range_nine.mp hu),
      fun d u v hd hd' hu => h.stepRemainders d u v hd hd' (range_nine.mp hu),
      fun d u v hd hd' hu hv => ?_,fun d u v w hd hd' hw => ?_⟩
    · obtain ⟨hr,hs⟩ := h.stepRegularity d u v hd hd' (range_nine.mp hu) hv
      refine ⟨fun X hx => ?_,hs⟩
      obtain ⟨k,hk⟩ := hr X hx
      exact ⟨nine.symm k,hk⟩
    · simpa only [range_nine] using h.stepAnalytic d u v w hd hd' hw

end
end Order

set_option maxHeartbeats 2200000 in
theorem bmsEstimatesOrder_nine_iff : BMSEstimatesOrder 9 ↔ BMSEstimates := by
  constructor <;> intro H <;> constructor <;>
    simpa only [Order.local_nine,Order.step_nine] using H.estimates

end ConformalPhi4.BMS
