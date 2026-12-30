import ConformalPhi4.WardBareMark

/-! §3, Lemma 3.1. The part of the marked fluctuation with at least one ordinary factor. -/
open MeasureTheory Filter Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling

lemma half_gate {b d : ℝ} (hb : 0 < b) {a : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal (d*b/3))
    {τ : ℂ} (hτ : τ ∈ lineDisk d) :
    ENNReal.ofReal ‖τ‖ * a ≤ ENNReal.ofReal (b/2) := by
  refine (mul_le_mul_of_nonneg_left ha zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change ‖τ‖ * d < 3/2 at hτ
  linarith [mul_lt_mul_of_pos_right hτ hb]

lemma cancel_half_gate {b M d : ℝ} (hb : 0 < b)
    {x t : ℝ≥0∞} (h : ENNReal.ofReal (b/2) * x ≤ ENNReal.ofReal (8*(M*b)*d) * t) :
    x ≤ ENNReal.ofReal (16*M*d) * t := by
  by_contra! hn
  have h₁ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (half_pos hb)).ne'
    ENNReal.ofReal_ne_top hn
  rw [← mul_assoc,← ENNReal.ofReal_mul (half_pos hb).le,
    show b/2*(16*M*d) = 8*(M*b)*d by ring] at h₁
  exact h₁.not_ge h

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X}

set_option maxHeartbeats 950000 in
theorem StepLine.attachment_estimate (T : StepLine M hL u K w y)
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hg : 0 < gbar)
    (hc : InCouplingRange A gbar (1/6) u.g u.m) (hh : 0 < activityRadius c gbar)
    (hCL : 0 < CL) (hcL : 0 < cL)
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    (hw : SupportedOnPolymers L 0 (fun X => w X))
    (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := stepCost K w L e gbar κ c K₀ CL 0
    globalFieldNorm L 0 0 h κ (fun X => K X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => K X) ≠ ⊤ →
    globalFieldNorm L 0 0 h κ (fun X => w X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => w X) ≠ ⊤ →
    (a.1 ≤ ENNReal.ofReal (d*cL/3) →
      globalFieldNorm L 1 p h κ T.attached ≤ ENNReal.ofReal (16*CL*d) *
        globalFieldNorm L 0 0 h κ (fun X => w X)) ∧
    (a.2 ≤ ENNReal.ofReal (d*cL/3) →
      globalZeroNorm L 1 p t T.attached ≤ ENNReal.ofReal (16*CL*d) *
        (ENNReal.ofReal K₀ * mixedInput w L h t κ)) := by
  intro h t a hKf hKz hwf hwz
  have hj (z) : JetLine L 1 d (fun τ => T.stretch τ z) :=
    jetLine_of_entire (fun X hx => T.stretch_entire H hk ha hg hc hh
      (supported_finite hL.pos hs hKf) (supported_finite hL.pos hw hwf) hx z) _
  have hgate {v : ℝ≥0∞} (h₀ : v ≤ ENNReal.ofReal (cL/2) + ENNReal.ofReal (cL/2)) :
      v ≤ ENNReal.ofReal cL := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves] at h₀
    exact h₀
  have hsum {v : ℝ≥0∞} (h₀ : v ≤ ENNReal.ofReal cL) :
      ENNReal.ofReal CL * v ≤ ENNReal.ofReal (CL*cL) := by
    rw [ENNReal.ofReal_mul hCL.le]
    exact mul_le_mul_of_nonneg_left h₀ zero_le
  have hb (τ z) := T.stretch_bounds H S hk ha hc hs hw τ z hKf hKz hwf hwz
  have hm : ENNReal.ofReal K₀ * mixedInput w L h t κ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨hwz,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwf⟩)
  constructor
  · intro h₀
    apply cancel_half_gate hcL
    rw [← T.stretch_diff hy]
    refine double_disk (p := p) (h := h) (q := some κ) hd hd' (mul_nonneg hCL.le hcL.le)
      ENNReal.ofReal_ne_top hwf hj (T.stretch_affine hy) (fun z hz τ hτ => ?_)
    have hg' := hgate (add_le_add (half_gate hcL h₀ hτ) hz)
    exact ((hb τ z).1 hg').trans (hsum hg')
  · intro h₀
    apply cancel_half_gate hcL
    rw [← T.stretch_diff hy]
    refine double_disk (p := p) (h := t) (q := none) hd hd' (mul_nonneg hCL.le hcL.le)
      ENNReal.ofReal_ne_top hm hj (T.stretch_affine hy) (fun z hz τ hτ => ?_)
    have hg' := hgate (add_le_add (half_gate hcL h₀ hτ) hz)
    exact ((hb τ z).2 hg').trans (hsum hg')

end
end ConformalPhi4.BMS
