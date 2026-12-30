import ConformalPhi4.WardIntegratedMark
import ConformalPhi4.WardExtractRest

/-! Combine the fluctuation attachments and the nonlinear extraction, at both radii. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ}

lemma globalCost_sum {F G : RemainderData σ hσ} (p h : ℝ) (q : Option ℝ)
    (hf : ∀ X, IsPoly L 1 X → ContDiff ℝ 9 (F X))
    (hg : ∀ X, IsPoly L 1 X → ContDiff ℝ 9 (G X)) :
    globalCost L 1 p h q (F+G) ≤ globalCost L 1 p h q F + globalCost L 1 p h q G := by
  have hz : globalCost L 1 p h q (0 : RemainderData σ hσ) = 0 := by
    cases q with
    | none => exact (zeroPolymerNorms L 1 p h 0).2
    | some κ => exact (zeroPolymerNorms L 1 p h κ).1
  have hn := global_scaled_difference (G := 0) (V := -G) p h q (-1) hg
    (fun _ _ => contDiff_const) (fun X hx => (hg X hx).neg)
    (fun X _ x => by simp)
  simp only [norm_neg,norm_one,ENNReal.ofReal_one,one_mul,hz,add_zero] at hn
  have h₁ := global_scaled_difference (G := -G) (V := F+G) p h q 1 hf
    (fun X hx => (hg X hx).neg) (fun X hx => (hf X hx).add (hg X hx))
    (fun X _ x => by simp [sub_eq_add_neg])
  simp only [norm_one,ENNReal.ofReal_one,one_mul] at h₁
  exact h₁.trans (add_le_add le_rfl hn)

namespace StepLine
variable {hL : Odd L} {y : Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η δ : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X} (T : StepLine M hL u K w y)

lemma remainder_sum (p h : ℝ) (q : Option ℝ)
    (hb : ∀ X, IsPoly L 1 X → ContDiff ℝ 9 (T.bare X)) :
    globalCost L 1 p h q (T.marked - T.bare) ≤ globalCost L 1 (p+4) h q T.attached +
      globalCost L 1 p h q T.enlarged := by
  rw [T.split_remainder]
  have hr (X) : ContDiff ℝ 9 (T.marked X) := (T.regular_marked X).fixed.smooth 0
  refine (globalCost_sum p h q
    (F := T.attached) (G := T.enlarged)
    (fun X hx => (((T.J 1 X).smooth).sub (T.J 0 X).smooth).sub (hb X hx))
    (fun X _ => (hr X).sub (T.inserted X).smooth)).trans ?_
  exact add_le_add (polymerNorm_weight_mono (L := L) (i := 1) (by linarith : p ≤ p+4)
    (fun X => localCost h q (T.attached X))) le_rfl

def restPrice (K₀ CL es er B : ℝ) :=
  16*B + 16*extractPrice K₀ CL es er * (4*B)

private lemma add_prices {K₀ CL es er B d : ℝ} (h₀ : 0 < K₀) (hC : 0 < CL)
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
theorem remainder
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    (H₄ : LocalEstimates K₁ K₀ Kv B A κ κ' c γ' G' σ L hσ e gbar (p+4) D M)
    (S₄ : StepEstimates K₁ K₀ B A κ κ' c b t₀ R σ L hσ hL e gbar (p+4) η D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hp : 0 < K₀)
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
    let a := stepCost K w L e gbar κ c K₀ B 0
    let m := ENNReal.ofReal (restPrice K₀ CL es er B * d)
    globalFieldNorm L 0 0 h κ (fun X => K X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => K X) ≠ ⊤ →
    globalFieldNorm L 0 0 h κ (fun X => w X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => w X) ≠ ⊤ →
    (a.1 ≤ ENNReal.ofReal (d*b/3) → ENNReal.ofReal B*a.1 ≤ ENNReal.ofReal (d*es/3) →
      3*er ≤ 2*d*(cL*gbar⁻¹) →
      globalFieldNorm L 1 p h κ (T.marked-T.bare) ≤ m * globalFieldNorm L 0 0 h κ (fun X => w X)) ∧
    (a.2 ≤ ENNReal.ofReal (d*b/3) → ENNReal.ofReal B*a.2 ≤ ENNReal.ofReal (d*es/3) →
      3*er ≤ 2*d*(cL*(gbar^2)⁻¹) →
      globalZeroNorm L 1 p t (T.marked-T.bare) ≤ m * (ENNReal.ofReal K₀ * mixedInput w L h t κ)) := by
  intro h t a m hKf hKz hwf hwz
  have h₀ := T.attachment_estimate H₄ S₄ hk ha hg hc hh hB hb hs hw hy hd hd' hKf hKz hwf hwz
  have h₁ := T.integrated_bounds H₄ S₄ hk ha hc hB hb hs hw hKf hKz hwf hwz
  have h₂ := T.extraction_error H S hk ha hp hδ hδ' hu hc hC hes her hd hd' hv
  have hj := T.fluctuation_bounds H₄ S₄ hk ha hc hs hw 0
  simp only [lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero] at hj
  have hf := hj hKf hKz
  have hlow : ENNReal.ofReal (d*b/3) ≤ ENNReal.ofReal (b/2) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have hle : ENNReal.ofReal (b/2) ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal (half_le_self hb.le)
  have hreg (X) (hx : IsPoly L 1 X) : ContDiff ℝ 9 (T.bare X) :=
    (T.stretch_entire H₄ hk ha hg hc hh (supported_finite hL.pos hs hKf)
      (supported_finite hL.pos hw hwf) hx 1).smooth 0
  constructor
  · intro ha' hest hr
    have hi := h₁.1 (ha'.trans hlow)
    have hn := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwf) hi
    have hx := h₂.1 hr ((hf.1 (ha'.trans (hlow.trans hle))).trans hest) hn
    exact (T.remainder_sum p h (some κ) hreg).trans
      (add_prices hp hC hes her hB hd (h₀.1 ha') hx hi)
  · intro ha' hest hr
    have hi := h₁.2 (ha'.trans hlow)
    have hn : ENNReal.ofReal K₀ * mixedInput w L h t κ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
        ⟨hwz,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwf⟩)
    have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) hi
    have hx := h₂.2 hr ((hf.2 (ha'.trans (hlow.trans hle))).trans hest) hfin
    exact (T.remainder_sum p t none hreg).trans
      (add_prices hp hC hes her hB hd (h₀.2 ha') hx hi)

end StepLine
end
end ConformalPhi4.BMS
