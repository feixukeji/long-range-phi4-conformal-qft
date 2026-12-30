import ConformalPhi4.WardOperatorFamily

/-! Zero-field remainder when the marked input uses a larger regulator.
Only the pre-extraction estimates see that regulator. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.BMS.StepLine
noncomputable section
open Flow Flow.FC Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk}
  {K₁ K₀ K₂ Kv CL A κ κ₂ κ' c γ G e gbar p cL es er η δ : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X} (T : StepLine M hL u K w y)

private lemma combine_prices {K₀ CL es er B d : ℝ} (h₀ : 0 < K₀) (hC : 0 < CL)
    (hes : 0 < es) (her : 0 < er) (hB : 0 < B) (hd : 0 < d) {a b v w : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal (16*B*d)*w)
    (hb : b ≤ ENNReal.ofReal (16*extractPrice K₀ CL es er*d) * v)
    (hv : v ≤ ENNReal.ofReal (4*B)*w) :
    a+b ≤ ENNReal.ofReal (restPrice K₀ CL es er B * d)*w := by
  have hp : 0 < extractPrice K₀ CL es er := by unfold extractPrice; positivity
  refine (add_le_add ha (hb.trans (mul_le_mul_of_nonneg_left hv zero_le))).trans_eq ?_
  rw [← mul_assoc,← add_mul,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold restPrice
  congr 2; ring

variable {B b t₀ R γ' G' : ℝ}

set_option maxHeartbeats 1500000 in
theorem star_error
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    (H₄ : LocalEstimates K₁ K₂ Kv B A κ₂ κ' c γ' G' σ L hσ e gbar (p+4) D M)
    (S₄ : StepEstimates K₁ K₂ B A κ₂ κ' c b t₀ R σ L hσ hL e gbar (p+4) η D M)
    (hk : 0 ≤ κ) (hk₂ : 0 ≤ κ₂) (ha : 0 ≤ fluctuationStrength L e κ') (hp : 0 < K₀)
    (hg : 0 < gbar) (hh : 0 < activityRadius c gbar)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A κ c e gbar δ η u)
    (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (hC : 0 < CL) (hes : 0 < es) (her : 0 < er) (hB : 0 < B) (hb : 0 < b)
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    (hw : SupportedOnPolymers L 0 (fun X => w X))
    (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hv : 3*(CL*gbar^2) ≤ 2*d*Real.log 2) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := stepCost K w L e gbar κ₂ c K₂ B 0
    let m := ENNReal.ofReal (restPrice K₀ CL es er B * d)
    globalFieldNorm L 0 0 h κ₂ (fun X => K X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => K X) ≠ ⊤ →
    globalFieldNorm L 0 0 h κ₂ (fun X => w X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => w X) ≠ ⊤ →
    (a.2 ≤ ENNReal.ofReal (d*b/3) → ENNReal.ofReal B*a.2 ≤ ENNReal.ofReal (d*es/3) →
      3*er ≤ 2*d*(cL*(gbar^2)⁻¹) →
      globalZeroNorm L 1 p t (T.marked-T.bare) ≤ m * (ENNReal.ofReal K₂ * mixedInput w L h t κ₂)) := by
  intro h t a m hKf hKz hwf hwz
  have h₀ := T.attachment_estimate H₄ S₄ hk₂ ha hg hc hh hB hb hs hw hy hd hd' hKf hKz hwf hwz
  have h₁ := T.integrated_bounds H₄ S₄ hk₂ ha hc hB hb hs hw hKf hKz hwf hwz
  have h₂ := T.extraction_error H S hk ha hp hδ hδ' hu hc hC hes her hd hd' hv
  have hj := T.fluctuation_bounds H₄ S₄ hk₂ ha hc hs hw 0
  simp only [lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero] at hj
  have hf := hj hKf hKz
  have hlow : ENNReal.ofReal (d*b/3) ≤ ENNReal.ofReal (b/2) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have hle : ENNReal.ofReal (b/2) ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal (half_le_self hb.le)
  have hreg (X) (hx : IsPoly L 1 X) : ContDiff ℝ 9 (T.bare X) :=
    (T.stretch_entire H₄ hk₂ ha hg hc hh (supported_finite hL.pos hs hKf)
      (supported_finite hL.pos hw hwf) hx 1).smooth 0
  · intro ha' hest hr
    have hi := h₁.2 (ha'.trans hlow)
    have hn : ENNReal.ofReal K₂ * mixedInput w L h t κ₂ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
        ⟨hwz,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwf⟩)
    have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) hi
    have hx := h₂.2 hr ((hf.2 (ha'.trans (hlow.trans hle))).trans hest) hfin
    exact (T.remainder_sum p t none hreg).trans
      (combine_prices hp hC hes her hB hd (h₀.2 ha') hx hi)

end
end ConformalPhi4.BMS.StepLine
