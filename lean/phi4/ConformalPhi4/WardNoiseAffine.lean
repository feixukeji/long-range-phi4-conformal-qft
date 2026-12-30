import ConformalPhi4.WardNoiseGlobal

/-! Affine dependence of the weighted fluctuation on an anchored input.
Only the difference is supported on the parent mark. -/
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

def along (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (K w : ∀ X, Activity σ hσ X) (r : Sm → ℝ) (z : ℂ) :=
  fluct ho e D μ u (perturb K w z) r 1

def slope (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (K w : ∀ X, Activity σ hσ X) (r : Sm → ℝ) :=
  along ho e D μ u K w r 1 - along ho e D μ u K w r 0

include hz in
theorem as_fine (J : ∀ X, Activity σ hσ X) (φ : Field σ hσ Z) (r : Sm → ℝ) :
    fluct ho e D.cov M.P u J r 1 Z φ =
      onFine L M.P r u.g u.m ((D.C : E3 → ℝ) 0) (ctAt L e D.cov) J Z
        (shrinkField ho (scalingDimension e) (X := kids L Z)
          (fun _ h => (mem_kids ho (i := 0) hz.2).mp h) φ) := by
  simp only [fluct,weightedTerm,dif_pos hz,one_mul]
  rfl

lemma supported_star {t : ℝ}
    (hj : SupportedOnPolymers L 0 (fun X => J X)) (hl : 1 ≤ L)
    (ht : globalZeroNorm L 0 0 t (fun X => J X) ≠ ⊤) (X) : zeroFieldNorm t (J X) ≠ ⊤ := by
  by_cases hx : IsPoly L 0 X
  · exact ne_top_of_le_ne_top ht (le_polymerNorm hl le_rfl hx _)
  rw [show (J X).toFun = fun _ => 0 from funext (hj X hx)]
  simp [zeroFieldNorm]

include hK hw hF hW in
theorem perturb_finite (hl : 1 ≤ L) (z : ℂ) (X) :
    fieldNorm (activityRadius c gbar) κ (perturb K w z X) ≠ ⊤ :=
  supported_finite hl (perturb_supported hK hw z)
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hF,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW⟩)
      (perturb_le K w L 0 0 _ _ 0 z).1) X

include hK hw hT hU in
theorem perturb_star (hl : 1 ≤ L) (z : ℂ) (X) :
    zeroFieldNorm (referenceRadius L e) (perturb K w z X) ≠ ⊤ :=
  supported_star _ (perturb_supported hK hw z) hl
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hT,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU⟩)
      (perturb_le K w L 0 0 0 0 _ z).2) X

include H hk ha hh hc H' hr hg hK hw hy hF hW in
theorem along_affine (ho : Odd L) (z : ℂ) (X : Finset Blk) (φ : Field σ hσ X) :
    let f := fun a => along ho e D.cov M.P u K w r a X φ
    Ins.Comb (up (L := L) y ∈ X) (1-z) z (f z) (f 0) (f 1) := by
  intro f
  by_cases hx : IsPoly L 1 X
  · have hline : LineAt y (1-z) z (perturb K w z) (perturb K w 0) (perturb K w 1) := by
      intro Y ψ
      rw [show perturb K w 0 Y ψ = K Y ψ by simp [perturb,Activity.add,Activity.smul]]
      exact perturb_line K w hy z Y ψ
    have h₁ := perturb_finite hK hw hF hW ho.pos
    have h₂ := hr.local H' hk ha (kids_level ho (i := 0) hx.2)
    simp only [f,along,as_fine hx]
    exact H.affine_fine ho hx hk ha hg hc hh hline (by ring) (h₁ 0) (h₁ 1)
      hr.meas h₂ _ _
  · have heq (a) : f a = 0 := fluct_supported _ _ _ X hx φ
    simp only [heq]
    exact Ins.Comb.zero

end
end ConformalPhi4.BMS.Joint
