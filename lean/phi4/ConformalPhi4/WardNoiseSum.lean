import ConformalPhi4.WardNoiseCost

/-! Summing the connected objects after inserting a general noise weight.
The majorant and hence its smallness threshold do not contain that weight. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
open Polymer Reblock Extraction Cluster ActBound
variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
  {ho : Odd L} {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y) {S : Finset Label}
  (hc : InCouplingRange A gbar (1/6) u.g u.m)
  (J : ∀ X, Activity σ hσ X) (hj : SupportedOnPolymers L 0 (fun X => J X))
  (hf : ∀ X, fieldNorm (activityRadius c gbar) κ (J X) ≠ ⊤)
  (ht : ∀ X, zeroFieldNorm (referenceRadius L e) (J X) ≠ ⊤)
  (τ : ℂ)
variable {K₃ C₃ G₃ γ₃ p₃ : ℝ}
  (H' : LocalEstimates K₁ K₃ Kv C₃ A (2*κ) (2*κ') c γ₃ G₃ σ L hσ e gbar p₃ D M)
  {r : Sm → ℝ} {b : ℝ} (hr : Noise M.P r b)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  {k : ℝ} (hs : 3*κ * (L:ℝ)^(1-2*scalingDimension e) ≤ k)
  (hz : IsPoly L 1 Z) (he : supp (cl (up (L := L))) S = Z) (hS : Ok (Tch L) S)

def connected (L : ℕ) (Z : Finset Blk) :=
  ((labels L (nb Z)).powerset.filter (Conn (tch (Tch L) (cl (up (L := L)))))).filter
    (fun S => supp (cl (up (L := L))) S = Z)

def fluct (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (J : ∀ X, Activity σ hσ X) (r : Sm → ℝ) (τ : ℂ) : RemainderData σ hσ :=
  fun Z φ => ∑ S ∈ connected L Z, weightedTerm ho e D μ u J r Z τ S φ

theorem fluct_supported (r : Sm → ℝ) :
    SupportedOnPolymers L 1 (fluct ho e D.cov M.P u J r τ) := by
  intro Z hZ φ
  simp [fluct,weightedTerm,hZ]

lemma sum_weights (L : ℕ) (Z : Finset Blk) (n : Finset Blk → ℝ≥0∞) (d : ℝ≥0∞) :
    (∑ S ∈ connected L Z, weightSum Z S L n d) =
      ENNReal.ofReal ((2:ℝ)^Z.card * majorant L (nb Z) (fun X => (n X).toReal) d.toReal Z) := by
  unfold majorant nact Extraction.act
  rw [mul_sum,ENNReal.ofReal_sum_of_nonneg]
  · rfl
  · intro S _
    refine mul_nonneg (by positivity) ?_
    split
    · exact prod_nonneg fun _ _ => cost_real (fun _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg _
    · exact le_rfl

def localMax (L : ℕ) (Z : Finset Blk) (n : Finset Blk → ℝ≥0∞) (d : ℝ≥0∞) :=
  ENNReal.ofReal ((2:ℝ)^Z.card * majorant L (nb Z) (fun X => (n X).toReal) d.toReal Z)

include H hk ha hh T hc hj hf ht H' hr hg hd hs in
theorem fluct_local (Z : Finset Blk) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let F := fluct ho e D.cov M.P u J r τ Z
    let a := ENNReal.ofReal ‖τ‖
    Regular F ∧
    fieldNorm h k F ≤ ENNReal.ofReal b * localMax L Z (hCost h κ J)
      (a * ENNReal.ofReal (CL*gbar^(1/4:ℝ))) ∧
    zeroFieldNorm t F ≤ ENNReal.ofReal b * localMax L Z (tCost h t κ K₀ J)
      (a * ENNReal.ofReal (CL*gbar)) := by
  intro h t F a
  by_cases hZ : IsPoly L 1 Z
  swap
  · have heq : F = fun _ => 0 := funext (fluct_supported J τ r Z hZ)
    rw [heq]
    exact ⟨Regular.const _,by simp [fieldNorm],by simp [zeroFieldNorm]⟩
  let W := weightedTerm ho e D.cov M.P u J r Z τ
  have hb (S) (hS : S ∈ connected L Z) := weightedTerm_bound H hk ha hh T hc J hj hf ht τ H'
    hr hg hd hs hZ (mem_filter.mp hS).2
  have hu (S) (hS : S ∈ connected L Z) : Regular (W S) := (hb S hS).1
  refine ⟨Regular.sum _ hu,(localCost_sum _ hu h (some k)).trans ?_,
    (localCost_sum _ hu t none).trans ?_⟩
  · rw [localMax,← sum_weights,mul_sum]
    exact sum_le_sum fun S hS => (hb S hS).2.1
  · rw [localMax,← sum_weights,mul_sum]
    exact sum_le_sum fun S hS => (hb S hS).2.2

open Step
attribute [local irreducible] Dg
lemma global_charged {n f : Finset Blk → ℝ≥0∞} {d : ℝ≥0∞} {β : ℝ}
    (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L)
    (hzero : ∀ X, ¬ IsPoly L 0 X → n X = 0) (hb : 0 ≤ β)
    (hn : polymerNorm L 0 0 n + d ≤ ENNReal.ofReal β)
    (hsmall : Dg L * (price L * β) ≤ 1)
    (hf : ∀ Z, IsPoly L 1 Z → f Z ≤ ENNReal.ofReal b * localMax L Z n d) :
    polymerNorm L 1 14 f ≤ ENNReal.ofReal b * ENNReal.ofReal (price L * β) := by
  let u := polymerNorm L 0 0 n
  have hfin : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hn)
  have hu : u.toReal + d.toReal ≤ β := by
    apply (ENNReal.ofReal_le_ofReal_iff hb).mp
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact (add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le).trans hn
  have hp := price_pos ho
  have hv := mul_le_mul_of_nonneg_left hu hp.le
  have hm := (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans hsmall
  refine (polymerNorm_mono_poly hf).trans ?_
  rw [polymerNorm_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact (global_sum ho hl ENNReal.toReal_nonneg ENNReal.toReal_nonneg hzero
    (ENNReal.ofReal_toReal hfin).symm.le hm (fun _ _ => le_rfl)).trans (ENNReal.ofReal_le_ofReal hv)

end
end ConformalPhi4.BMS.Joint
