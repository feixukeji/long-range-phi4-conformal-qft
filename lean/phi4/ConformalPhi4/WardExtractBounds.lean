import ConformalPhi4.WardExtractLine

/-! Shrink the stability radius while enlarging the ordinary extraction data. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk} {X : Finset Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η δ : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X}

theorem ExtractionStable.scale {R B r : ℝ} {v : Cov} {g m : ℂ}
    {F₀ : Finset Blk → Blk → ℂ} {F₁ : ∀ (_W : Finset Blk) (l : Blk), Field σ hσ {l} → ℂ}
    {N : ∀ l, (Field σ hσ {l} → ℂ) → ℝ≥0∞}
    (H : ExtractionStable L e R v g m F₀ F₁ N)
    (hb : ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm L l, F₀ W l‖ ≤ B)
    {τ : ℂ} (hv : ‖τ‖*B ≤ Real.log 2) (hr : ‖τ‖*r ≤ R) :
    ExtractionStable L e r v g m (fun W l => τ * F₀ W l) (fun W l x => τ * F₁ W l x) N := by
  intro l hl
  constructor
  · rw [← mul_sum,norm_mul]
    exact (mul_le_mul_of_nonneg_left (hb _ hl) (norm_nonneg _)).trans hv
  · intro z hz
    have h := (H l hl).2 (fun W => z W * τ) (fun W hw => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hz W hw) (norm_nonneg _)).trans (by linarith))
    simp only [← mul_add,← mul_assoc]
    exact h

theorem globalCost_paint (K w : ∀ X, Activity σ hσ X) (p h : ℝ) (q : Option ℝ) (τ z : ℂ) :
    globalCost L 1 p h q (fun X => paint K w τ z X) ≤
      ENNReal.ofReal ‖τ‖ * globalCost L 1 p h q (fun X => K X) +
      ENNReal.ofReal ‖z‖ * globalCost L 1 p h q (fun X => w X) := by
  unfold globalCost
  rw [← polymerNorm_mul,← polymerNorm_mul]
  refine le_trans (polymerNorm_mono_poly ?_) (polymerNorm_add_le _ _ _ _ _)
  intro X _
  cases q with
  | none =>
    exact (fieldJet_add_le ((K X).smul τ) ((w X).smul z) h 0).trans
      (add_le_add (fieldJet_smul_le τ (K X) h 0) (fieldJet_smul_le z (w X) h 0))
  | some k =>
    exact (fieldNorm_add_le h k ((K X).smul τ) ((w X).smul z)).trans
      (add_le_add (fieldNorm_smul_le h k τ (K X)) (fieldNorm_smul_le h k z (w X)))

namespace StepLine
variable (T : StepLine M hL u K w y)

def charge (p h : ℝ) (q : Option ℝ) (τ z : ℂ) :=
  ENNReal.ofReal ‖τ‖ * globalCost L 1 (p+4) h q (fun X => T.J 0 X) +
  ENNReal.ofReal ‖z‖ * globalCost L 1 (p+4) h q (fun X => T.inserted X)

set_option maxHeartbeats 750000 in
theorem crossing_bound
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ')
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A κ c e gbar δ η u)
    (hc : InCouplingRange A gbar (1/6) u.g u.m) (τ z : ℂ)
    (hv : ‖τ‖*(CL*gbar^2) ≤ Real.log 2) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let b := ENNReal.ofReal K₀ * (ENNReal.ofReal es + ENNReal.ofReal (CL / er))
    (‖τ‖*er ≤ cL*gbar⁻¹ → T.charge p h (some κ) τ z ≤ ENNReal.ofReal es →
      globalFieldNorm L 1 p h κ (T.crossing τ z) ≤ b) ∧
    (‖τ‖*er ≤ cL*(gbar^2)⁻¹ → T.charge p t none τ z ≤ ENNReal.ofReal es →
      globalZeroNorm L 1 p t (T.crossing τ z) ≤ b) := by
  intro h t b
  let G₀ := fun W l => τ * stepF₀ L e D.cov M.P u W l
  let G₁ := fun W l x => τ * stepF₁ L e D.cov M.P u W l x
  have hf (W : Finset Blk) (l : Blk) : Regular (G₁ W l) :=
    (Regular.const τ).mul ((H.traceBound hk (Z := {l}) (i := l.lev) (by simp) ha).extract_regular
      D hL _ _ _)
  let F := fun W l => (hf W l).choose
  have he : (fun W l φ => F W l φ) = G₁ := funext fun W => funext fun l => (hf W l).choose_spec
  obtain ⟨_,_,h₁,h₂⟩ := S.extractionStability δ u hδ hδ' hu
  have hm := (S.stepCoefficients δ u hδ hδ' hu).2.2.2
  have hx := S.extractionBound _ _ hc (T.mixture τ z) G₀ F er (T.mixture_supported τ z) le_rfl
  rw [he] at hx
  constructor
  · intro hr hs
    have ht := (globalCost_paint (L := L) (T.J 0) T.inserted (p+4) h (some κ) τ z).trans hs
    exact (hx.1 (h₁.scale hm hv hr) ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) zero_le)
  · intro hr hs
    have ht := (globalCost_paint (L := L) (T.J 0) T.inserted (p+4) t none τ z).trans hs
    exact (hx.2 (h₂.scale hm hv hr) ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) zero_le)

end StepLine
end
end ConformalPhi4.BMS
