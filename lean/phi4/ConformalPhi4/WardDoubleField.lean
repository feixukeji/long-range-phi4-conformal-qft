import ConformalPhi4.WardJointGlobal

/-! The h remainder with different input and output regulators. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.StepLine
noncomputable section
open Flow Flow.FC Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk}
  {K₁ K₀ K₂ Kv CL A κ κ₂ κ' c γ G e gbar cL es er η δ : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X} (T : StepLine M hL u K w y)
  {B b B₂ γ' G' : ℝ}
attribute [local irreducible] Dg

set_option maxHeartbeats 1600000 in
theorem field_error
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar 10 D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar 10 η D M)
    (H₄ : LocalEstimates K₁ K₂ Kv B₂ A κ₂ κ' c γ' G' σ L hσ e gbar (10+4) D M)
    (hl : (4096:ℝ)^9 ≤ L) (hdim : 0 ≤ scalingDimension e)
    (hscale : 3*κ₂ * (L:ℝ)^(1-2*scalingDimension e) ≤ κ)
    (hk : 0 ≤ κ) (hk₂ : 0 ≤ κ₂) (ha : 0 ≤ fluctuationStrength L e κ') (hp : 0 < K₀)
    (hg : 0 < gbar) (hh : 0 < activityRadius c gbar)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A κ c e gbar δ η u)
    (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (hC : 0 < CL) (hes : 0 < es) (her : 0 < er) (hB : 0 < B) (hb : 0 < b)
    (hCL : B₂ ≤ B) (hprice : Joint.price L ≤ B) (hroot : Dg L * (Joint.price L * b) ≤ 1)
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    (hw : SupportedOnPolymers L 0 (fun X => w X))
    (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hv : 3*(CL*gbar^2) ≤ 2*d*Real.log 2) :
    let h := activityRadius c gbar
    let a := (stepCost K w L e gbar κ₂ c K₂ B 0).1
    let n := globalFieldNorm L 0 0 h κ₂ (fun X => w X)
    globalFieldNorm L 0 0 h κ₂ (fun X => K X) ≠ ⊤ → n ≠ ⊤ →
    a ≤ ENNReal.ofReal (d*b/3) → ENNReal.ofReal B*a ≤ ENNReal.ofReal (d*es/3) →
    3*er ≤ 2*d*(cL*gbar⁻¹) →
    globalFieldNorm L 1 10 h κ (T.marked-T.bare) ≤
      ENNReal.ofReal (restPrice K₀ CL es er B * d) * n := by
  intro h a n hKf hwf h₀ hest hr
  have hj (z) : JetLine L 1 d (fun τ => T.stretch τ z) :=
    jetLine_of_entire (fun X hx => T.stretch_entire H₄ hk₂ ha hg hc hh
      (supported_finite hL.pos hs hKf) (supported_finite hL.pos hw hwf) hx z) _
  have h₁ := Joint.stretch_global H₄ hk₂ ha hh T hl hdim hscale hg hc hs hw hCL hprice hb hroot
  have hgate {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal (b/2) + ENNReal.ofReal (b/2)) :
      x ≤ ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves] at hx
    exact hx
  have hsum {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal b) :
      ENNReal.ofReal B * x ≤ ENNReal.ofReal (B*b) := by
    rw [ENNReal.ofReal_mul hB.le]; exact mul_le_mul_of_nonneg_left hx zero_le
  have hlow := h₀.trans (ENNReal.ofReal_le_ofReal (show d*b/3 ≤ b/2 by nlinarith))
  have hu' : globalFieldNorm L 1 14 h κ T.attached ≤ ENNReal.ofReal (16*B*d) * n := by
    apply cancel_half_gate hb
    rw [← T.stretch_diff hy]
    refine double_disk (p := 14) (h := h) (q := some κ) hd hd' (mul_nonneg hB.le hb.le)
      ENNReal.ofReal_ne_top hwf hj (T.stretch_affine hy) (fun z hz τ hτ => ?_)
    have hs' := hgate (add_le_add (half_gate hb h₀ hτ) hz)
    exact (h₁ τ z hs').trans (hsum hs')
  have h₃ := h₁ 1
  simp only [T.stretch_one,norm_one,ENNReal.ofReal_one,one_mul] at h₃
  have hi : globalFieldNorm L 1 14 h κ (fun X => T.inserted X) ≤ ENNReal.ofReal (4*B) * n := by
    refine T.inserted_cost 14 h (some κ) hb hB hwf fun z hz => ?_
    have h' := hgate (add_le_add hlow hz)
    exact (h₃ z h').trans (hsum h')
  have hj₀ := h₃ 0
  simp only [norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero] at hj₀
  have hJ := (hj₀ (hlow.trans (ENNReal.ofReal_le_ofReal (half_le_self hb.le)))).trans hest
  have hn := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwf) hi
  rw [show (14:ℝ) = 10+4 by norm_num] at hJ hn
  have hx := (T.extraction_error H S hk ha hp hδ hδ' hu hc hC hes her hd hd' hv).1 hr hJ hn
  have hreg (X) (hx : IsPoly L 1 X) : ContDiff ℝ 9 (T.bare X) :=
    (T.stretch_entire H₄ hk₂ ha hg hc hh (supported_finite hL.pos hs hKf)
      (supported_finite hL.pos hw hwf) hx 1).smooth 0
  have h14 : (10:ℝ)+4 = 14 := by norm_num
  rw [← h14] at hu' hi
  refine (T.remainder_sum 10 h (some κ) hreg).trans
    ((add_le_add hu' (hx.trans (mul_le_mul_of_nonneg_left hi zero_le))).trans_eq ?_)
  have he : 0 < extractPrice K₀ CL es er := by unfold extractPrice; positivity
  rw [← mul_assoc,← add_mul,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold restPrice
  congr 2; ring

end
end ConformalPhi4.BMS.StepLine
