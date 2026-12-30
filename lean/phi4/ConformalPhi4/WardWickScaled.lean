import ConformalPhi4.WardWickFine

/-! After multiplication by the uncovered potential the principal
coefficient is exactly the free-field scaling coefficient. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}
open Projection Spatial
variable {z : E3} (x : X) (hz : z ∈ cube x.val.pos) (j : Power)
  (B : TraceBound σ hσ X) {Z : Finset Blk} (ho : Odd L)
  (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
local notation "VX" => Field σ hσ X
variable {K₀ Kv CL A κ' c G gbar p : ℝ} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 < κ') (hg : 0 < gbar) (hc : 0 < c)
  (hl : 0 < L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)
  {g m : ℂ} (hgm : InCouplingRange A gbar (1/6) g m)
variable {K' CL' G' : ℝ}
  (H' : LocalEstimates K₁ K' Kv CL' A (4*κ) (2*κ') c (1/8) G' σ L hσ e gbar 0 D M)
  {w : Activity σ hσ X} (hw : w.toFun = mark x z j g m ((D.C : E3 → ℝ) 0))
  (hp : fluctNorm (referenceRadius L e) κ (fluctuationStrength L e κ')
    (diff (X := X) (hσ := hσ) (weight g m ((D.C : E3 → ℝ) 0))
      (weight g m (ctAt L e D.cov))) ≤ ENNReal.ofReal (CL*gbar))
  (hZ : IsPoly L 1 Z) (hd : 0 ≤ scalingDimension e)

def scaled (D : CovarianceData K₁ σ L e) (g m : ℂ) (x : Z) (u : E3) (j : Power)
    (φ : Field σ hσ Z) : ℂ :=
  (((L:ℝ)^(-scalingDimension e))^j.degree : ℝ) *
    (poly x u j ((D.Cp : E3 → ℝ) 0) φ * Complex.exp (-coarse L e D.cov g m φ))

def term (ho : Odd L) (hu : ∀ x ∈ X, up (L := L) x ∈ Z) (M : FluctuationLaw D)
    (w : Activity σ hσ X) (g m : ℂ) (φ : Field σ hσ Z) : ℂ :=
  meanMark M.P w (shrinkField ho (scalingDimension e) hu φ) * uncovered L e D.cov g m X φ

include hz hZ in
theorem term_sub (M : FluctuationLaw D) (g m : ℂ) (w : Activity σ hσ X) :
    (fun φ => term ho hu M w g m φ -
      scaled D g m (parent hu x) ((L:ℝ)⁻¹ • z) j φ) =
    fun φ => rest M w x z j g m (shrinkField ho (scalingDimension e) hu φ) *
      uncovered L e D.cov g m X φ := by
  funext φ
  rw [term,scaled,rest,sub_mul,mark,mul_assoc]
  have ht := tilde_join ho hZ hu e D.cov g m φ
  unfold tilde at ht
  rw [poly_shrink x hz j ho hu φ D]
  rw [ht,mul_assoc]

include hz hw H H' hk ha hg hc hx h8 hgm hp hZ hd in
theorem term_star :
    let t := referenceRadius L e
    let u := (L:ℝ)⁻¹ • z
    let f := fun φ => term ho hu M w g m φ - scaled D g m (parent hu x) u j φ
    Regular f ∧ zeroFieldNorm t f ≤ price K₀ κ' ((D.C : E3 → ℝ) 0) t j *
      ENNReal.ofReal (CL*gbar) * 2^X.card * 2^Z.card := by
  intro t u f
  obtain ⟨hr,hb⟩ := fine_star x hz j H hk ha hg hc ho.pos hx h8 hgm H' hw hp
  have hα : 0 ≤ fluctuationStrength L e κ' := by unfold fluctuationStrength; positivity
  obtain ⟨hU,hV⟩ := H.uncovered_bounds hk hα ho hg hgm hZ X
  have ht : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold f u
  rw [term_sub x hz j ho hu hZ]
  refine ⟨(hr.shrink ho hu _ hd).mul hU,?_⟩
  have h₁ := fieldJet_shrink_le ho hd hu hr t 0
  rw [map_zero] at h₁
  exact (fieldJet_mul_le (hr.shrink ho hu _ hd) hU ht 0).trans
    (mul_le_mul (h₁.trans hb) (hV 0).2 zero_le zero_le)

end
end ConformalPhi4.BMS.Wick
