import ConformalPhi4.WardNoiseAffine

/-! A linear coefficient can be estimated on an input ball of any
positive radius. No division by the marked norm is needed. -/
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
variable (hK : SupportedOnPolymers L 0 (fun X => K X))
  (hw : SupportedOnPolymers L 0 (fun X => w X))
  (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0)
  (hF : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => K X) ≠ ⊤)
  (hW : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (hT : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => K X) ≠ ⊤)
  (hU : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
open Step
attribute [local irreducible] Dg
variable (hl : (4096:ℝ)^9 ≤ L) {β : ℝ} (hβ : 0 < β)
  (hsmall : Dg L * (price L * β) ≤ 1)

lemma add_halves_le {s t : ℝ≥0∞} (hb : 0 < β)
    (hs : s ≤ ENNReal.ofReal (β/2)) (ht : t ≤ ENNReal.ofReal (β/2)) :
    s + t ≤ ENNReal.ofReal β := by
  refine (add_le_add hs ht).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

theorem line_cost {h : ℝ} {q : Option ℝ} {a : ℝ≥0∞} {d : ℝ}
    (hβ : 0 < β) (ha : a ≠ ⊤) (hd : 0 ≤ d) (F : ℂ → RemainderData σ hσ)
    (hR : ∀ z X, Regular (F z X))
    (heq : ∀ z X, ∀ φ, F z X φ - F 0 X φ = z * (F 1 X φ - F 0 X φ))
    (hcost : ∀ z : ℂ, ENNReal.ofReal ‖z‖ * a ≤ ENNReal.ofReal (β/2) →
      globalCost L 1 p h q (F z) ≤ ENNReal.ofReal (d*β)) :
    globalCost L 1 p h q (F 1 - F 0) ≤ ENNReal.ofReal (4*d)*a := by
  have h₀ := hcost 0 (by simp)
  have h₁ (z : ℂ) (hz : ENNReal.ofReal ‖z‖ * a ≤ ENNReal.ofReal (β/2)) :
      ENNReal.ofReal ‖z‖ * globalCost L 1 p h q (F 1 - F 0) ≤ ENNReal.ofReal (2*(d*β)) := by
    refine (global_scaled_difference p h q z (fun X _ => (hR z X).fixed.smooth 0)
      (fun X _ => (hR 0 X).fixed.smooth 0)
      (fun X _ => ((hR 1 X).sub (hR 0 X)).fixed.smooth 0)
      (fun X _ => heq z X)).trans ((add_le_add (hcost z hz) h₀).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),two_mul]
  have h₂ := scale_from_disks ha ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top h₁
  by_contra! hn
  have h₃ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (half_pos hβ)).ne'
    ENNReal.ofReal_ne_top hn
  rw [← mul_assoc,← ENNReal.ofReal_mul (half_pos hβ).le,show β/2*(4*d) = 2*(d*β) by ring] at h₃
  exact h₃.not_ge h₂

lemma along_total (L : ℕ) (h t κ K₀ CL gbar : ℝ) (K w : ∀ X, Activity σ hσ X) (z : ℂ) :
    let u := totalCost L h t κ K₀ CL gbar (perturb K w z) 1
    let a := totalCost L h t κ K₀ CL gbar K 1
    u.1 ≤ a.1 + ENNReal.ofReal ‖z‖ * globalFieldNorm L 0 0 h κ (fun X => w X) ∧
    u.2 ≤ a.2 + ENNReal.ofReal ‖z‖ * (ENNReal.ofReal K₀ * mixedInput w L h t κ) := by
  intro u a
  obtain ⟨h₁,h₂⟩ := perturb_le K w L 0 0 h κ t z
  simp only [u,a,totalCost]
  constructor
  · rw [add_right_comm _ (ENNReal.ofReal ‖(1:ℂ)‖ * _)]
    exact add_le_add h₁ le_rfl
  · rw [add_right_comm _ (ENNReal.ofReal ‖(1:ℂ)‖ * _)]
    refine add_le_add ((mul_le_mul_of_nonneg_left (add_le_add h₂
      (mul_le_mul_of_nonneg_left h₁ zero_le)) zero_le).trans_eq ?_) le_rfl
    simp only [lineSize,mixedInput,mul_add]
    ring

include H hk ha hh T hc H' hr hg hd hs hK hw hF hW hT hU hl hβ hsmall in
theorem along_bound (z : ℂ) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let F := along ho e D.cov M.P u K w r z
    let a := totalCost L h t κ K₀ CL gbar K 1
    let v := ENNReal.ofReal (b * price L * β)
    (∀ Z, Regular (F Z)) ∧
      (a.1 ≤ ENNReal.ofReal (β/2) →
        ENNReal.ofReal ‖z‖ * globalFieldNorm L 0 0 h κ (fun X => w X) ≤ ENNReal.ofReal (β/2) →
        globalFieldNorm L 1 14 h k F ≤ v) ∧
      (a.2 ≤ ENNReal.ofReal (β/2) →
        ENNReal.ofReal ‖z‖ * (ENNReal.ofReal K₀ * mixedInput w L h t κ) ≤ ENNReal.ofReal (β/2) →
        globalZeroNorm L 1 14 t F ≤ v) := by
  intro h t F a v
  have hb := fluct_global H hk ha hh T hc _ (perturb_supported hK hw z)
    (perturb_finite hK hw hF hW ho.pos z) (perturb_star hK hw hT hU ho.pos z) 1 H' hr hg hd hs hl hβ.le hsmall
  have he : ENNReal.ofReal b * ENNReal.ofReal (price L * β) = v := by
    rw [← ENNReal.ofReal_mul hr.nn,← mul_assoc]
  have h₁ := along_total L h t κ K₀ CL gbar K w z
  exact ⟨hb.1,fun h₀ hz => (hb.2.1 (h₁.1.trans (add_halves_le hβ h₀ hz))).trans_eq he,
    fun h₀ hz => (hb.2.2 (h₁.2.trans (add_halves_le hβ h₀ hz))).trans_eq he⟩

end
end ConformalPhi4.BMS.Joint
