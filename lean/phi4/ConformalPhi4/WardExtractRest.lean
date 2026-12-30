import ConformalPhi4.WardExtractBounds

/-! §3.1. The extraction error includes the vacuum coefficient on the mark. -/
open MeasureTheory Filter Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.StepLine
noncomputable section
open Flow Flow.FC Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η δ : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X} (T : StepLine M hL u K w y)

def extractPrice (K₀ CL es er : ℝ) := K₀ * (es+CL/er) / es

private theorem on_disk {a b d : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hb : 3*a ≤ 2*d*b) {τ : ℂ} (ht : τ ∈ lineDisk d) : ‖τ‖ * a ≤ b := by
  change ‖τ‖ * d < 3/2 at ht
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_right ht.le ha,hb]

set_option maxHeartbeats 1000000 in
theorem extraction_error
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hK₀ : 0 < K₀)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A κ c e gbar δ η u)
    (hc : InCouplingRange A gbar (1/6) u.g u.m) (hCL : 0 < CL) (hes : 0 < es) (her : 0 < er)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hv : 3*(CL*gbar^2) ≤ 2*d*Real.log 2) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let r := ENNReal.ofReal (d*es/3)
    let m := ENNReal.ofReal (16*extractPrice K₀ CL es er*d)
    let J := fun X => (T.J 0 X).toFun
    let V := fun X => (T.inserted X).toFun
    (3*er ≤ 2*d*(cL*gbar⁻¹) → globalFieldNorm L 1 (p+4) h κ J ≤ r →
      globalFieldNorm L 1 (p+4) h κ V ≠ ⊤ →
      globalFieldNorm L 1 p h κ T.enlarged ≤ m * globalFieldNorm L 1 (p+4) h κ V) ∧
    (3*er ≤ 2*d*(cL*(gbar^2)⁻¹) → globalZeroNorm L 1 (p+4) t J ≤ r →
      globalZeroNorm L 1 (p+4) t V ≠ ⊤ →
      globalZeroNorm L 1 p t T.enlarged ≤ m * globalZeroNorm L 1 (p+4) t V) := by
  intro h t r m J V
  have ht (l : Blk) : TraceBound σ hσ {l} := H.traceBound hk (i := l.lev) (by simp) ha
  have hj (z) : JetLine L 1 d (fun τ => T.crossing τ z) :=
    jetLine_of_entire (fun X hx => T.crossing_entire (fun l _ => ht l) hx z) _
  have hg {v : ℝ≥0∞} (h : v ≤ ENNReal.ofReal (es/2) + ENNReal.ofReal (es/2)) :
      v ≤ ENNReal.ofReal es := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves] at h
    exact h
  let B := extractPrice K₀ CL es er
  have hp : 0 < B := by unfold B extractPrice; positivity
  have he : ENNReal.ofReal K₀ * (ENNReal.ofReal es + ENNReal.ofReal (CL/er)) =
      ENNReal.ofReal (B*es) := by
    unfold B extractPrice
    rw [div_mul_cancel₀ _ hes.ne',ENNReal.ofReal_mul hK₀.le,
      ENNReal.ofReal_add hes.le (by positivity)]
  have hB (τ z : ℂ) (hτ : τ ∈ lineDisk d) :=
    T.crossing_bound H S hk ha hδ hδ' hu hc τ z (on_disk hd (by positivity) hv hτ)
  constructor
  · intro hR hJ hV
    apply cancel_half_gate (M := B) (d := d) hes
    rw [← T.crossing_diff]
    refine double_disk (p := p) (h := h) (q := some κ) hd hd' (mul_nonneg hp.le hes.le)
      ENNReal.ofReal_ne_top hV hj T.crossing_affine (fun z hz τ hτ => ?_)
    exact ((hB τ z hτ).1 (on_disk hd her.le hR hτ)
      (hg (add_le_add (half_gate hes hJ hτ) hz))).trans_eq he
  · intro hR hJ hV
    apply cancel_half_gate (M := B) (d := d) hes
    rw [← T.crossing_diff]
    refine double_disk (p := p) (h := t) (q := none) hd hd' (mul_nonneg hp.le hes.le)
      ENNReal.ofReal_ne_top hV hj T.crossing_affine (fun z hz τ hτ => ?_)
    exact ((hB τ z hτ).2 (on_disk hd her.le hR hτ)
      (hg (add_le_add (half_gate hes hJ hτ) hz))).trans_eq he

end
end ConformalPhi4.BMS.StepLine
