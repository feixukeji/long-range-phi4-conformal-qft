import ConformalPhi4.WardWeightChange

/-! Local Wick columns including the actual extraction. -/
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

def rate (L : ℕ) (e : ℝ) (j : Power) := ((L:ℝ)^(-scalingDimension e))^j.degree

def predicted (M : FluctuationLaw D) (u : StepInput σ hσ)
    (x : X) (z : E3) (j : Power) (φ : VX) :=
  (rate L e j : ℂ) * mark x z j (Weights.next M u).1 (Weights.next M u).2 ((D.Cp : E3 → ℝ) 0) φ

variable {u : StepInput σ hσ}

include hz B in
theorem scaled_cost {a : ℝ≥0∞} (ht : 0 < t) (ho : Odd L) (hd : 0 ≤ scalingDimension e)
    (hb : zeroFieldNorm t (Weights.gap (X := X) M u) ≤ a) :
    let f := fun φ : VX => scaled D u.g u.m x z j φ - predicted M u x z j φ
    Regular f ∧ zeroFieldNorm t f ≤ j.cost ((D.Cp : E3 → ℝ) 0) t * a := by
  intro f
  let p := poly (hσ := hσ) x z j ((D.Cp : E3 → ℝ) 0)
  let g := Weights.gap (X := X) M u
  have hp : Regular p := regular x hz j B _
  have hV (g m : ℂ) (v : ℝ) : Regular (weight (X := X) (hσ := hσ) g m v) :=
    (B.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hG : Regular g := (hV _ _ _).sub (hV _ _ _)
  have hf : f = fun φ => -(rate L e j : ℂ) * (p φ * g φ) := by
    funext φ
    simp only [f,p,g,scaled,predicted,mark,Weights.gap,Weights.nextV,rate]
    ring
  have hs : ‖-(rate L e j : ℂ)‖ ≤ 1 := by
    have hl : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ rate L e j by unfold rate; positivity)]
    exact pow_le_one₀ (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr hd))
  rw [hf]
  have h₁ := localCost_const (q := none) (h := t) (hp.mul hG) (-(rate L e j : ℂ))
  refine ⟨(Regular.const _).mul (hp.mul hG),h₁.trans ?_⟩
  refine (mul_le_of_le_one_left zero_le ((ENNReal.ofReal_le_ofReal hs).trans_eq
    ENNReal.ofReal_one)).trans ?_
  exact (fieldJet_mul_le hp hG ht.le 0).trans
    (mul_le_mul (budget x hz j B _ ht).zero hb zero_le zero_le)

variable {K' CL' G' : ℝ}
  (H' : LocalEstimates K₁ K' Kv CL' A (4*κ) (2*κ') c (1/8) G' σ L hσ e gbar 0 D M)
  {w : Activity σ hσ X} (hw : w.toFun = mark x z j u.g u.m ((D.C : E3 → ℝ) 0))
  (hp : fluctNorm (referenceRadius L e) κ (fluctuationStrength L e κ')
    (diff (X := X) (hσ := hσ) (weight u.g u.m ((D.C : E3 → ℝ) 0))
      (weight u.g u.m (ctAt L e D.cov))) ≤ ENNReal.ofReal (CL*gbar))
  (hZ : IsPoly L 1 Z) (hd : 0 ≤ scalingDimension e)

include hz H H' hk ha hg hc hx h8 hw hp hZ hd in
theorem local_step (hgm : InCouplingRange A gbar (1/6) u.g u.m)
    {a : ℝ≥0∞} (hb : zeroFieldNorm (referenceRadius L e) (Weights.gap (X := Z) M u) ≤ a) :
    let t := referenceRadius L e
    let f := fun φ => term ho hu M w u.g u.m φ -
      predicted M u (parent hu x) ((L:ℝ)⁻¹ • z) j φ
    Regular f ∧ zeroFieldNorm t f ≤
      price K₀ κ' ((D.C : E3 → ℝ) 0) t j * ENNReal.ofReal (CL*gbar) * 2^X.card * 2^Z.card +
      j.cost ((D.Cp : E3 → ℝ) 0) t * a := by
  intro t f
  have hα : 0 ≤ fluctuationStrength L e κ' := by unfold fluctuationStrength; positivity
  have ht : 0 < t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr ho.pos) _
  have he : (L:ℝ)⁻¹ • z ∈ cube (parent hu x).val.pos := shrink_cube ho x.val ⟨_,hz,rfl⟩
  obtain ⟨h₁,h₂⟩ := term_star x hz j ho hu H hk ha hg hc hx h8 hgm H' hw hp hZ hd
  obtain ⟨h₃,h₄⟩ := scaled_cost (parent hu x) he j (H.traceBound hk hZ.2 hα) ht ho hd hb
  let p := scaled (hσ := hσ) D u.g u.m (parent hu x) ((L:ℝ)⁻¹ • z) j
  have h₅ : f = fun φ => (term ho hu M w u.g u.m φ - p φ) +
      (p φ - predicted M u (parent hu x) ((L:ℝ)⁻¹ • z) j φ) := by
    funext; simp [f]
  rw [h₅]
  exact JetBound.add (φ := 0) (h := t) ⟨h₁,h₂⟩ ⟨h₃,h₄⟩

end
end ConformalPhi4.BMS.Wick
