import ConformalPhi4.WardStretch

/-! B9 with a large radius for the background, independent of the amplitude of the mark. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X}

def paintBase (K : ∀ X, Activity σ hσ X) (τ : ℂ) (X) := (K X).smul τ

theorem paint_cost (L : ℕ) (h t κ : ℝ) (K w : ∀ X, Activity σ hσ X) (τ z : ℂ) :
    let s := lineSize (paintBase K τ) w L 0 0 h κ t z
    s.1 ≤ ENNReal.ofReal ‖τ‖ * globalFieldNorm L 0 0 h κ (fun X => K X) +
      ENNReal.ofReal ‖z‖ * globalFieldNorm L 0 0 h κ (fun X => w X) ∧
    s.2 ≤ ENNReal.ofReal ‖τ‖ * globalZeroNorm L 0 0 t (fun X => K X) +
      ENNReal.ofReal ‖z‖ * globalZeroNorm L 0 0 t (fun X => w X) := by
  unfold lineSize globalFieldNorm globalZeroNorm
  constructor
  · refine add_le_add ?_ le_rfl
    rw [← polymerNorm_mul]
    exact polymerNorm_mono_poly fun X _ => fieldNorm_smul_le h κ τ (K X)
  · refine add_le_add ?_ le_rfl
    rw [← polymerNorm_mul]
    exact polymerNorm_mono_poly fun X _ => fieldJet_smul_le τ (K X) t 0

namespace StepLine
variable (T : StepLine M hL u K w y)

lemma stretchP_bound (h t κ α : ℝ) (τ : ℂ) (l : Blk) :
    jointNorm h κ α (fun ζ => T.stretchP τ l ζ) ≤
      ENNReal.ofReal ‖τ‖ * jointNorm h κ α (fun ζ => T.P l ζ) ∧
    fluctNorm t κ α (fun ζ => T.stretchP τ l ζ) ≤
      ENNReal.ofReal ‖τ‖ * fluctNorm t κ α (fun ζ => T.P l ζ) := by
  unfold jointNorm fluctNorm
  simp only [ENNReal.mul_iSup,div_eq_mul_inv,← mul_assoc]
  exact ⟨iSup_mono fun ζ => iSup_mono fun φ =>
    mul_le_mul_of_nonneg_right (fieldJet_smul_le τ (T.P l ζ) h φ) zero_le,
    iSup_mono fun ζ => mul_le_mul_of_nonneg_right (fieldJet_smul_le τ (T.P l ζ) t 0) zero_le⟩

set_option maxHeartbeats 900000 in
theorem stretch_bounds
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ')
    (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    (hw : SupportedOnPolymers L 0 (fun X => w X)) (τ z : ℂ) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := stepCost K w L e gbar κ c K₀ CL 0
    let b := ENNReal.ofReal ‖τ‖ * a.1 +
      ENNReal.ofReal ‖z‖ * globalFieldNorm L 0 0 h κ (fun X => w X)
    let b' := ENNReal.ofReal ‖τ‖ * a.2 +
      ENNReal.ofReal ‖z‖ * (ENNReal.ofReal K₀ * mixedInput w L h t κ)
    globalFieldNorm L 0 0 h κ (fun X => K X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => K X) ≠ ⊤ →
    globalFieldNorm L 0 0 h κ (fun X => w X) ≠ ⊤ →
    globalZeroNorm L 0 0 t (fun X => w X) ≠ ⊤ →
    (b ≤ ENNReal.ofReal cL → globalFieldNorm L 1 p h κ (T.stretch τ z) ≤ ENNReal.ofReal CL * b) ∧
    (b' ≤ ENNReal.ofReal cL → globalZeroNorm L 1 p t (T.stretch τ z) ≤ ENNReal.ofReal CL * b') := by
  intro h t a b b' hf ht hf' ht'
  let α := fluctuationStrength L e κ'
  have hp := T.local_bounds H hc
  have h₁ : (⨆ l : {l : Blk // l.lev = 0},
      jointNorm h κ α (fun ζ => T.stretchP τ l.val ζ)) ≤
      ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar^(1/4:ℝ)) := iSup_le fun l =>
    (T.stretchP_bound h t κ α τ l).1.trans
      (mul_le_mul_of_nonneg_left (hp _ l.property).1 zero_le)
  have h₂ : (⨆ l : {l : Blk // l.lev = 0},
      fluctNorm t κ α (fun ζ => T.stretchP τ l.val ζ)) ≤
      ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar) := iSup_le fun l =>
    (T.stretchP_bound h t κ α τ l).2.trans
      (mul_le_mul_of_nonneg_left (hp _ l.property).2 zero_le)
  obtain ⟨hF,hT⟩ := paint_cost L h t κ K w τ z
  have hK : SupportedOnPolymers L 0 (fun X => paintBase K τ X) := by
    intro X hx ζ
    change τ • K X ζ = 0
    rw [show K X ζ = 0 from hs X hx ζ,smul_zero]
  have hm (l : Blk) (hl : l.lev = 0) (x) :
      Measurable fun ζ => T.stretchP τ l (restrictSmooth σ hσ _ ζ) x :=
    measurable_const.mul (T.meas l hl x)
  obtain ⟨F,Z⟩ := fluctuation_perturb (paintBase K τ) w H S hk ha hc hK hw (T.stretchP τ) hm z
    (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf'⟩) hF,
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h₁⟩)
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht,ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht'⟩) hT)
  have hb := add_le_add hF h₁
  have hz := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hT
    (mul_le_mul_of_nonneg_left hF (zero_le : 0 ≤ ENNReal.ofReal ((t/h)^9))))
      (zero_le : 0 ≤ ENNReal.ofReal K₀)) h₂
  have he (s : ℝ≥0∞) (h₀ : s = b) := h₀.le
  have hb' := hb.trans (he _ (by
    simp only [b,a,stepCost,lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero]; ring))
  have he' (s : ℝ≥0∞) (h₀ : s = b') := h₀.le
  have hz' := hz.trans (he' _ (by
    simp only [b',a,stepCost,lineSize,mixedInput,h,t,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero]; ring))
  exact ⟨fun h₀ => (F (hb'.trans h₀)).trans (mul_le_mul_of_nonneg_left hb' zero_le),
    fun h₀ => (Z (hz'.trans h₀)).trans (mul_le_mul_of_nonneg_left hz' zero_le)⟩

end StepLine
end
end ConformalPhi4.BMS
