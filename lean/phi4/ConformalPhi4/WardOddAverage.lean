import ConformalPhi4.WardOddIBP

/-! Integrate the first Gaussian identity against the bare source.
Both expectations are divided by the same partition function. -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (BC Gf Jf KK XX V1 v1)
set_option maxHeartbeats 1500000
variable {D : DCutoff} {Δ g μ c : ℝ} {L n m q M : ℕ}
  {C : Sm} {j χ : E3 → ℝ} {γ : Measure Sm} {f : Test}

variable [IsProbabilityMeasure γ] (h : Ward1.GF γ id C) (hj : BC j) (hc : Continuous j)
  (hχ : BC χ) (hχ₀ : ∀ x, 0 ≤ χ x) (hg : 0 < g)
local notation "W" => Gf j χ g μ c

include h hj hc hχ hχ₀ hg in
theorem ibp_integrated (hz : (∫ φ, W φ ∂γ) ≠ 0) :
    avg γ W (BMS.FluctuationLaw.smearSource j) =
      (∫ x, j x * sourceCov j C x) -
        ∫ y, χ y * sourceCov j C y * avg γ W (fun φ : Sm => v1 g μ c ((φ : E3 → ℝ) y)) := by
  let Z := ∫ φ, W φ ∂γ
  let v := fun y => ∫ φ : Sm, W φ * v1 g μ c ((φ : E3 → ℝ) y) ∂γ
  have hG : Ward1.UM γ (fun φ _ => W φ) := Ward1.um_G h hj hχ hχ₀ hg
  have hv := hG.mul (Ward1.um_v1 (g := g) (μ := μ) (c := c) h)
  have hb : BC (fun y => χ y * v y) :=
    hχ.mul_bd hv.meas_E fun _ => by obtain ⟨M,hM⟩ := hv.bd_E; exact ⟨M,fun y _ => hM y⟩
  let K := fun p : E3 × E3 => (C : E3 → ℝ) (p.1-p.2)
  have hK : Continuous K := (sm_cont _).comp (continuous_fst.sub continuous_snd)
  have h₁ : Integrable (fun x => j x * ∫ y, j y * K (x,y)) :=
    Ward1.int2L hj hj hK.measurable (Ward1.cont_bd hK)
  have h₂ : Integrable (fun x => j x * ∫ y, (χ y * v y) * K (x,y)) :=
    Ward1.int2L hj hb hK.measurable (Ward1.cont_bd hK)
  have h₃ : (∫ φ : Sm, W φ * BMS.FluctuationLaw.smearSource j φ ∂γ) =
      (∫ x, j x * sourceCov j C x) * Z -
        ∫ y, χ y * sourceCov j C y * v y := by
    have h₄ (φ : Sm) : W φ * BMS.FluctuationLaw.smearSource j φ =
        ∫ x, j x * (W φ * (φ : E3 → ℝ) x) := by
      unfold BMS.FluctuationLaw.smearSource
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm ..)
    have hu : Ward1.UM γ (fun φ x => W φ * (φ : E3 → ℝ) x) := hG.mul h.um
    simp only [h₄,hu.swap hj]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x =>
      ibp_weighted (μ := μ) (c := c) h hj hc hχ hχ₀ hg x)) ?_
    change (∫ x, (j x * ∫ y, j y * K (x,y)) * Z -
      j x * ∫ y, (χ y * v y) * K (x,y)) = _
    rw [integral_sub (h₁.mul_const Z) h₂,integral_mul_const,
      Ward1.swap2 hj hj hK.measurable (Ward1.cont_bd hK),
      Ward1.swap2 hj hb hK.measurable (Ward1.cont_bd hK)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => mul_right_comm (χ y) (v y) (sourceCov j C y))
  rw [avg,h₃,sub_div,mul_div_cancel_right₀ _ hz]
  simp only [avg,← mul_div_assoc,integral_div,v]

end
end ConformalPhi4.Limit
