import ConformalPhi4.WardNoiseEntire

/-! Power counting with a weighted average, using an independent
parameter for ordinary factors. -/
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

include hy hz in
lemma stretched_zero (ho : Odd L) (r : Sm → ℝ) (z : ℂ) (φ : Field σ hσ Z) :
    stretched ho e D.cov M.P u K w r 0 z Z φ = z * naked ho e D.cov M.P u K w r Z φ := by
  unfold naked stretched fluct
  rw [mul_sum]
  refine sum_congr rfl fun C hC => ?_
  have hn := (mem_filter.mp (mem_filter.mp hC).1).2.1
  rw [weightedTerm,weightedTerm,dif_pos hz,dif_pos hz]
  unfold wgt
  dsimp only
  split_ifs with h
  · rw [← mul_assoc,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun ζ => ?_
    simp only [Pi.mul_apply,Finset.prod_apply,zero_mul]
    rw [lonely hn h ho.pos hy _ z,mul_left_comm]
  · rw [mul_zero]

include H hk ha hh hc H' hr hg hK hw hy hF hW in
lemma stretched_affine (ho : Odd L) (z : ℂ) (X) (hx : IsPoly L 1 X) (φ : Field σ hσ X) :
    let F := stretched ho e D.cov M.P u K w r
    F 1 z X φ - F 0 z X φ - (F 1 0 X φ - F 0 0 X φ) =
      z * (F 1 1 X φ - F 0 1 X φ - (F 1 0 X φ - F 0 0 X φ)) := by
  intro F
  simp only [F,stretched_one,stretched_zero hx hy]
  linear_combination along_eq H hk ha hh hc H' hr hg hK hw hy hF hW ho z X φ

include hy in
lemma stretched_diff (ho : Odd L) (r : Sm → ℝ) :
    let F := stretched ho e D.cov M.P u K w r
    (F 1 1 - F 0 1) - (F 1 0 - F 0 0) =
      slope ho e D.cov M.P u K w r - naked ho e D.cov M.P u K w r := by
  intro F
  funext X φ
  by_cases hx : IsPoly L 1 X
  · simp only [F,Pi.sub_apply,stretched_one,slope,stretched_zero hx hy,zero_mul,one_mul]
    ring
  have he (a b) : F a b X φ = 0 := fluct_supported _ _ _ _ hx _
  have he' (z) : along ho e D.cov M.P u K w r z X φ = 0 := fluct_supported _ _ _ _ hx _
  have hn : naked ho e D.cov M.P u K w r X φ = 0 := he 0 1
  simp only [Pi.sub_apply,slope,he,he',hn,sub_zero]

lemma paint_total (L : ℕ) (h t κ K₀ CL gbar : ℝ) (K w : ∀ X, Activity σ hσ X) (τ z : ℂ) :
    let a := totalCost L h t κ K₀ CL gbar K 1
    (totalCost L h t κ K₀ CL gbar (paint K w τ z) τ).2 ≤
      ENNReal.ofReal ‖τ‖ * a.2 + ENNReal.ofReal ‖z‖ * (ENNReal.ofReal K₀ * mixedInput w L h t κ) := by
  intro a
  have h₁ := perturb_le (paintBase K τ) w L 0 0 h κ t z
  have h₂ := paint_cost L h t κ K w τ z
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (h₁.2.trans h₂.2)
    (mul_le_mul_of_nonneg_left (h₁.1.trans h₂.1) zero_le)) zero_le) le_rfl).trans_eq ?_
  simp only [totalCost,a,mixedInput,norm_one,ENNReal.ofReal_one,one_mul,mul_add]
  ring

include H hk ha hh T hc H' hr hg hd hs hK hw hF hW hT hU hl hβ hsmall in
theorem stretched_bound (τ z : ℂ) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := totalCost L h t κ K₀ CL gbar K 1
    ENNReal.ofReal ‖τ‖ * a.2 ≤ ENNReal.ofReal (β/2) →
    ENNReal.ofReal ‖z‖ * (ENNReal.ofReal K₀ * mixedInput w L h t κ) ≤ ENNReal.ofReal (β/2) →
    globalZeroNorm L 1 14 t (stretched ho e D.cov M.P u K w r τ z) ≤
      ENNReal.ofReal (b * price L * β) := by
  intro h t a hτ hz
  have hn : SupportedOnPolymers L 0 (fun X => paintBase K τ X) := by
    intro X hx φ
    change τ * K X φ = 0
    rw [show K X φ = 0 from hK _ hx _,mul_zero]
  have h₁ : globalFieldNorm L 0 0 h κ (fun X => paint K w τ z X) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW⟩)
      ((perturb_le (paintBase K τ) w L 0 0 h κ t z).1.trans (paint_cost L h t κ K w τ z).1)
  have h₂ : globalZeroNorm L 0 0 t (fun X => paint K w τ z X) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU⟩)
      ((perturb_le (paintBase K τ) w L 0 0 h κ t z).2.trans (paint_cost L h t κ K w τ z).2)
  have h₃ : SupportedOnPolymers L 0 (fun X => paint K w τ z X) := perturb_supported hn hw z
  have h₄ := fluct_global H hk ha hh T hc (paint K w τ z) h₃
    (supported_finite ho.pos h₃ h₁) (supported_star _ h₃ ho.pos h₂) τ H' hr hg hd hs hl hβ.le hsmall
  exact (h₄.2.2 ((paint_total L h t κ K₀ CL gbar K w τ z).trans (add_halves_le hβ hτ hz))).trans_eq
    (by rw [← ENNReal.ofReal_mul hr.nn,← mul_assoc])

include H hk ha hh T hc H' hr hg hd hs hK hw hy hF hW hT hU hl hβ hsmall in
theorem attachment_bound {d : ℝ} (hd₀ : 0 < d) (hd' : d ≤ 1/2) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := totalCost L h t κ K₀ CL gbar K 1
    a.2 ≤ ENNReal.ofReal (d*β/3) →
    globalZeroNorm L 1 14 t (slope ho e D.cov M.P u K w r - naked ho e D.cov M.P u K w r)
      ≤ ENNReal.ofReal (16*(b*price L)*d) * (ENNReal.ofReal K₀ * mixedInput w L h t κ) := by
  intro h t a h₀
  have hj (z : ℂ) : JetLine L 1 d (fun τ => stretched ho e D.cov M.P u K w r τ z) :=
    jetLine_of_entire (fun X hx => stretched_entire H hk ha hh hc H' hr hg hx hK hw hF hW ho z) _
  apply cancel_half_gate hβ
  rw [← stretched_diff hy ho r]
  refine double_disk (p := 14) (h := t) (q := none) hd₀ hd'
    (mul_nonneg (mul_nonneg hr.nn (price_pos ho).le) hβ.le) ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨hU, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW⟩)) hj
    (stretched_affine H hk ha hh hc H' hr hg hK hw hy hF hW ho) (fun z hz τ hτ => ?_)
  exact stretched_bound H hk ha hh T hc H' hr hg hd hs hK hw hF hW hT hU hl hβ hsmall
    τ z (half_gate hβ h₀ hτ) hz

end
end ConformalPhi4.BMS.Joint
