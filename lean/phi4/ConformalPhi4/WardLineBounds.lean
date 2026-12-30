import ConformalPhi4.WardCoefficient

/-! Compose B9 at p+4 with B11 at p. The two gates are independent,
so a large field norm on the star circle only has to be finite. -/

open MeasureTheory Filter Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X}

def stepCost (K w : ∀ X, Activity σ hσ X) (L : ℕ) (e gbar κ c K₀ B : ℝ) (z : ℂ) :
    ℝ≥0∞ × ℝ≥0∞ :=
  let h := activityRadius c gbar
  let t := referenceRadius L e
  let s := lineSize K w L 0 0 h κ t z
  (s.1 + ENNReal.ofReal (B*gbar^(1/4:ℝ)),
   ENNReal.ofReal K₀ * (s.2 + ENNReal.ofReal ((t/h)^9) * s.1) + ENNReal.ofReal (B*gbar))

namespace StepLine
variable (T : StepLine M hL u K w y)

theorem local_bounds
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hc : InCouplingRange A gbar (1/6) u.g u.m) (l : Blk) (hl : l.lev = 0) :
    let α := fluctuationStrength L e κ'
    jointNorm (activityRadius c gbar) κ α (fun ζ => T.P l ζ) ≤
        ENNReal.ofReal (CL*gbar^(1/4:ℝ)) ∧
      fluctNorm (referenceRadius L e) κ α (fun ζ => T.P l ζ) ≤ ENNReal.ofReal (CL*gbar) := by
  have he : (fun ζ => (T.P l ζ).toFun) =
      BMS.localP u.g u.m ((D.C:E3 → ℝ) 0) (ctAt L e D.cov) :=
    funext fun ζ => funext (T.localP l hl ζ)
  rw [he]
  have h := H.pBound l _ _ (1/6) (by norm_num) le_rfl hc
  unfold ctAt scalingDimension
  rw [show -(2*((3-e)/4)) = -(3-e)/2 by ring]
  exact h

set_option maxHeartbeats 850000 in
theorem fluctuation_bounds
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ')
    (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    (hw : SupportedOnPolymers L 0 (fun X => w X)) (z : ℂ) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let s := lineSize K w L 0 0 h κ t z
    let b := stepCost K w L e gbar κ c K₀ CL z
    s.1 ≠ ⊤ → s.2 ≠ ⊤ →
      (b.1 ≤ ENNReal.ofReal cL → globalFieldNorm L 1 p h κ (fun X => T.J z X) ≤
        ENNReal.ofReal CL * b.1) ∧
      (b.2 ≤ ENNReal.ofReal cL → globalZeroNorm L 1 p t (fun X => T.J z X) ≤
        ENNReal.ofReal CL * b.2) := by
  intro h t s b hf hz
  have hP := T.local_bounds H hc
  have h₁ : (⨆ l : {l : Blk // l.lev = 0},
      jointNorm h κ (fluctuationStrength L e κ') (fun ζ => T.P l.val ζ)) ≤
      ENNReal.ofReal (CL*gbar^(1/4:ℝ)) := iSup_le fun l => (hP l l.property).1
  have h₂ : (⨆ l : {l : Blk // l.lev = 0},
      fluctNorm t κ (fluctuationStrength L e κ') (fun ζ => T.P l.val ζ)) ≤
      ENNReal.ofReal (CL*gbar) := iSup_le fun l => (hP l l.property).2
  obtain ⟨hF,hZ⟩ := fluctuation_perturb K w H S hk ha hc hs hw T.P T.meas z
    (ENNReal.add_ne_top.mpr ⟨hf,ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁⟩) hz
  rw [T.formula]
  exact ⟨fun hb => (hF ((add_le_add le_rfl h₁).trans hb)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) zero_le),
    fun hb => (hZ ((add_le_add le_rfl h₂).trans hb)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) zero_le)⟩

variable {B b t₀ R γ' G' δ : ℝ}
theorem bounds
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    (H₄ : LocalEstimates K₁ K₀ Kv B A κ κ' c γ' G' σ L hσ e gbar (p+4) D M)
    (S₄ : StepEstimates K₁ K₀ B A κ κ' c b t₀ R σ L hσ hL e gbar (p+4) η D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ')
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A κ c e gbar δ η u)
    (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    (hw : SupportedOnPolymers L 0 (fun X => w X)) (z : ℂ) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let s := lineSize K w L 0 0 h κ t z
    let a := stepCost K w L e gbar κ c K₀ B z
    let v := ENNReal.ofReal B
    s.1 ≠ ⊤ → s.2 ≠ ⊤ →
      (a.1 ≤ ENNReal.ofReal b → v*a.1 ≤ ENNReal.ofReal es →
        globalFieldNorm L 1 p h κ (T.output z) ≤
          ENNReal.ofReal K₀ * (v*a.1 + ENNReal.ofReal (CL / (cL*gbar⁻¹)))) ∧
      (a.2 ≤ ENNReal.ofReal b → v*a.2 ≤ ENNReal.ofReal es →
        globalZeroNorm L 1 p t (T.output z) ≤
          ENNReal.ofReal K₀ * (v*a.2 + ENNReal.ofReal (CL / (cL*(gbar^2)⁻¹)))) := by
  intro h t s a v hf hz
  obtain ⟨hF,hZ⟩ := T.fluctuation_bounds H₄ S₄ hk ha hc hs hw z hf hz
  obtain ⟨f,g⟩ := H.background_bound hk ha S hδ hδ' hu hc (T.J z) (T.support z)
  exact ⟨fun h₁ h₂ => (f ((hF h₁).trans h₂)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hF h₁) le_rfl) zero_le),
    fun h₁ h₂ => (g ((hZ h₁).trans h₂)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hZ h₁) le_rfl) zero_le)⟩

end StepLine
end
end ConformalPhi4.BMS
