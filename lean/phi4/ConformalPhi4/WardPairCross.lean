import ConformalPhi4.WardPairBound

/-! Second coefficient extraction on separate disks. The zero-field
bound requires only the zero-field gate for the moving background. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint.Pair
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
variable {K₄ C₄ G₄ γ₄ cL es er δ η : ℝ}
  (H₄ : LocalEstimates K₁ K₄ Kv C₄ A k κ' c γ₄ G₄ σ L hσ e gbar 11 D M)
  (S₀ : StepEstimates K₁ K₄ C₄ A k κ' c cL es er σ L hσ ho e gbar 11 η D M)
  (hk' : 0 ≤ k) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A k c e gbar δ η u)
  (h₄ : 0 < K₄) (hC : 0 < C₄) (hes : 0 < es) (her : 0 < er)
  (hbg : price L * β ≤ es/2)

variable {v : ∀ X, Activity σ hσ X} {x : Blk}
  (hv : SupportedOnPolymers L 0 (fun X => v X))
  (hx : ∀ X, x ∉ X → ∀ φ, v X φ = 0)
  (hV : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => v X) ≠ ⊤)
  (hZ : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => v X) ≠ ⊤)

include hβ in
lemma second_cost {t : ℝ} {q : Option ℝ} {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (F : ℂ → RemainderData σ hσ)
    (hR : ∀ z X, Regular (F z X))
    (heq : ∀ z X, ∀ φ, F z X φ - F 0 X φ = z * (F 1 X φ - F 0 X φ))
    (hcost : ∀ z : ℂ, ENNReal.ofReal ‖z‖ * b ≤ ENNReal.ofReal (β/4) →
      globalCost L 1 11 t q (F z) ≤ a) :
    globalCost L 1 11 t q (F 1 - F 0) ≤ ENNReal.ofReal (8/β)*a*b := by
  have h₀ := hcost 0 (by simp)
  have h₁ (z : ℂ) (hz : ENNReal.ofReal ‖z‖ * b ≤ ENNReal.ofReal (β/4)) :
      ENNReal.ofReal ‖z‖ * globalCost L 1 11 t q (F 1 - F 0) ≤ a+a := by
    refine (global_scaled_difference 11 t q z (fun X _ => (hR z X).fixed.smooth 0)
      (fun X _ => (hR 0 X).fixed.smooth 0)
      (fun X _ => ((hR 1 X).sub (hR 0 X)).fixed.smooth 0)
      (fun X _ => heq z X)).trans (add_le_add (hcost z hz) h₀)
  have h₂ := scale_from_disks hb ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ha,ha⟩) h₁
  by_contra! hn
  have h₃ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (show 0 < β/4 by positivity)).ne'
    ENNReal.ofReal_ne_top hn
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    show β/4*(8/β) = 2 by field_simp; ring,ENNReal.ofReal_ofNat,two_mul] at h₃
  exact h₃.not_ge h₂

lemma quarter {u v : ℝ≥0∞} (hb : 0 < β)
    (h₁ : u ≤ ENNReal.ofReal (β/4)) (h₂ : v ≤ ENNReal.ofReal (β/4)) :
    u + v ≤ ENNReal.ofReal (β/2) := by
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

include H hk ha hh hc H' hr hg hd hs hK hw hF hW hT hU hl hβ hsmall hy H₄ S₀ hk' hδ hδ' hu h₄ hC hes her hbg hv hx hV hZ in
theorem crossing_bound :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := ENNReal.ofReal (responsePrice L K₄ C₄ es er * b)
    let F := crossing ho e D.cov M.P u K w v r
    let U := totalCost L h t κ K₀ CL gbar K 1
    let N := fun V : ∀ X, Activity σ hσ X => globalFieldNorm L 0 0 h κ (fun X => V X)
    let Q := fun V => ENNReal.ofReal K₀ * mixedInput (hσ := hσ) V L h t κ
    SupportedOnPolymers L 1 F ∧ At (up (L := L) y) F ∧ At (up (L := L) x) F ∧
    (∀ X, Regular (F X)) ∧
    (U.1 ≤ ENNReal.ofReal (β/4) →
      globalFieldNorm L 1 11 h k F ≤ ENNReal.ofReal (8/β) * (a * N w) * N v) ∧
    (U.2 ≤ ENNReal.ofReal (β/4) →
      globalZeroNorm L 1 11 t F ≤ ENNReal.ofReal (8/β) * (a * Q w) * Q v) := by
  intro h t a F U N Q
  let G := fun z => raw ho e D.cov M.P u (perturb K v z) w r
  have hG (z) :
      let U' := totalCost L h t κ K₀ CL gbar (perturb K v z) 1
      SupportedOnPolymers L 1 (G z) ∧ At (up (L := L) y) (G z) ∧ (∀ X, Regular (G z X)) ∧
      (U'.1 ≤ ENNReal.ofReal (β/2) → globalFieldNorm L 1 11 h k (G z) ≤ a * N w) ∧
      (U'.2 ≤ ENNReal.ofReal (β/2) → globalZeroNorm L 1 11 t (G z) ≤ a * Q w) := by
    have hs' := perturb_supported hK hv z
    have hf := perturb_global hF hV z
    obtain ⟨T'⟩ := H.stepLine (u := u) hk ha ho hd hg hh hc hs' hw hf hW hy
    exact raw_bound H hk ha hh T' hc H' hr hg hd hs hs' hw hy hf hW (perturb_global_star hT hZ z)
      hU hl hβ hsmall H₄ S₀ hk' hδ hδ' hu h₄ hC hes her hbg
  have hreg (z X) := (hG z).2.2.1 X
  have he := raw_line H hk ha hh hc H' hr hg hK hw hF hW hv hx hV ho
  have hw₀ : Q w ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hU,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW⟩)
  have hv₀ : Q v ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hZ,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV⟩)
  have ht' (z) := along_total L h t κ K₀ CL gbar K v z
  refine ⟨fun X hX φ => sub_eq_zero.mpr (((hG 1).1 X hX φ).trans ((hG 0).1 X hX φ).symm),
    fun X hX φ => sub_eq_zero.mpr (((hG 1).2.1 X hX φ).trans ((hG 0).2.1 X hX φ).symm),
    fun X hX φ => sub_eq_zero.mpr ?_,fun X => (hreg 1 X).sub (hreg 0 X),?_,?_⟩
  · exact ((raw_affine H hk ha hh hc H' hr hg hK hw hF hW hv hx hV ho 1 X φ).2 hX).1
  · intro h₁
    exact second_cost (t := h) (q := some k) hβ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW)
      hV G hreg he fun z hz => (hG z).2.2.2.1 ((ht' z).1.trans (quarter hβ h₁ hz))
  · intro h₂
    exact second_cost (t := t) (q := none) hβ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw₀)
      hv₀ G hreg he fun z hz => (hG z).2.2.2.2 ((ht' z).2.trans (quarter hβ h₂ hz))

end
end ConformalPhi4.BMS.Joint.Pair
