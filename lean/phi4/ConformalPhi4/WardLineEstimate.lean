import ConformalPhi4.WardLineScale

/-! A homogeneous bound for the full marked coefficient at the two independent radii. -/
open MeasureTheory Filter Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X} {B b t₀ R γ' G' δ : ℝ}

private lemma coefficient_le {f : ℂ → ℝ≥0∞} {m a s d C : ℝ≥0∞} (hs : s ≠ ⊤)
    (hd : d ≠ ⊤) (hc : C ≠ ⊤) (h : ∀ z, ENNReal.ofReal ‖z‖ * m ≤ f z + f 0)
    (ha : a ≤ d) (hf : ∀ z, a + ENNReal.ofReal ‖z‖ * s ≤ d + d → f z ≤ C) :
    d * m ≤ (C+C)*s := by
  refine scale_from_disks hs hd (ENNReal.add_ne_top.mpr ⟨hc,hc⟩) fun z hz =>
    (h z).trans (add_le_add (hf z (add_le_add ha hz)) (hf 0 ?_))
  simp only [norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero]
  exact ha.trans le_self_add

set_option maxHeartbeats 900000 in
theorem StepLine.coefficient_bounds (T : StepLine M hL u K w y)
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    (H₄ : LocalEstimates K₁ K₀ Kv B A κ κ' c γ' G' σ L hσ e gbar (p+4) D M)
    (S₄ : StepEstimates K₁ K₀ B A κ κ' c b t₀ R σ L hσ hL e gbar (p+4) η D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ')
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A κ c e gbar δ η u)
    (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    (hw : SupportedOnPolymers L 0 (fun X => w X))
    {d : ℝ≥0∞} (hb : d+d ≤ ENNReal.ofReal b) (ht : ENNReal.ofReal B*(d+d) ≤ ENNReal.ofReal es) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := stepCost K w L e gbar κ c K₀ B 0
    let v := ENNReal.ofReal B * (d+d)
    let cf := ENNReal.ofReal K₀ * (v + ENNReal.ofReal (CL / (cL*gbar⁻¹)))
    let cz := ENNReal.ofReal K₀ * (v + ENNReal.ofReal (CL / (cL*(gbar^2)⁻¹)))
    a.1 ≤ d → a.2 ≤ d →
    globalFieldNorm L 0 0 h κ (fun X => K X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => K X) ≠ ⊤ →
    globalFieldNorm L 0 0 h κ (fun X => w X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => w X) ≠ ⊤ →
      d * globalFieldNorm L 1 p h κ T.marked ≤
        (cf+cf) * globalFieldNorm L 0 0 h κ (fun X => w X) ∧
      d * globalZeroNorm L 1 p t T.marked ≤
        (cz+cz) * (ENNReal.ofReal K₀ * mixedInput w L h t κ) := by
  intro h t a v cf cz hf hz hKf hKz hwf hwz
  have hd := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_self_add (a := d) (b := d)).trans hb)
  have hv : v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have hv' (r : ℝ) : ENNReal.ofReal K₀ * (v + ENNReal.ofReal r) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hv,ENNReal.ofReal_ne_top⟩)
  have hn : ENNReal.ofReal K₀ * mixedInput w L h t κ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨hwz,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwf⟩)
  have hB (z : ℂ) := T.bounds H S H₄ S₄ hk ha hδ hδ' hu hc hs hw z
    (ENNReal.add_ne_top.mpr ⟨hKf,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwf⟩)
    (ENNReal.add_ne_top.mpr ⟨hKz,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwz⟩)
  have he := stepCost_add K w L e gbar κ c K₀ B
  constructor
  · refine coefficient_le hwf hd (hv' _) (T.scale_field p h κ) hf fun z h' => ?_
    have h₁ := (he z).1.trans_le h'
    have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le : 0 ≤ ENNReal.ofReal B)
    exact ((hB z).1 (h₁.trans hb) (h₂.trans ht)).trans
      (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) zero_le)
  · refine coefficient_le hn hd (hv' _) (T.scale_star p t) hz fun z h' => ?_
    have h₁ := (he z).2.trans_le h'
    have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le : 0 ≤ ENNReal.ofReal B)
    exact ((hB z).2 (h₁.trans hb) (h₂.trans ht)).trans
      (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) zero_le)

end
end ConformalPhi4.BMS
