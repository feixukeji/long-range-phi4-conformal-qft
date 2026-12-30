import ConformalPhi4.WardNoiseSingle

/-! Orthogonality of the noise to constants leaves precisely the B4 difference. -/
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
local notation "parentY" => up (L := L) y
variable (hy₀ : y.lev = 0)
  (hoff : ∀ X, X ≠ {y} → (w X).toFun = fun _ => 0)
  (hat : ∀ φ, w {y} φ = Complex.exp (-potential Set.univ u.g u.m ((D.C : E3 → ℝ) 0) φ))
  (hmean : ∫ ζ, (r ζ:ℂ) ∂M.P = 0)

include H hk ha hh T hc H' hr hg hy₀ hat hmean in
lemma centered_average :
    average M.P r (fun ζ ψ => w {y} (ζ + ψ)) =
      average M.P r (fun ζ => (T.stretchP 1 y ζ).toFun) := by
  have := M.probability
  have hx : ∀ x ∈ ({y} : Finset Blk), x.lev = 0 := by simpa using hy₀
  have hi := (weighted_regular H' hk ha hh hx hr (T.joint_P H hk ha hg hc 1 y hy₀)).1
  have hir : Integrable r M.P := hr.mem.integrable (by norm_num)
  funext ψ
  let v := Complex.exp (-potential Set.univ u.g u.m (ctAt L e D.cov) ψ)
  have he (ζ : Sm) :
      (r ζ:ℂ) * w {y} (restrictSmooth σ hσ _ ζ + ψ) =
      (r ζ:ℂ) * (T.stretchP 1 y (restrictSmooth σ hσ _ ζ)) ψ + (r ζ:ℂ) * v := by
    rw [hat]
    simp only [StepLine.stretchP,Activity.smul,Pi.smul_apply,one_smul,T.localP _ hy₀,localP,v]
    ring
  unfold average
  simp_rw [he]
  refine (integral_add (hi ψ) (hir.ofReal.mul_const v)).trans ?_
  erw [integral_mul_const,hmean,zero_mul,add_zero]

def isolatedPrice (L : ℕ) := (2:ℝ)^14 * (L:ℝ)^5 * 4

include H hk ha hh T hc H' hr hg hd hy₀ hoff hat hmean in
theorem naked_bound (hCL : 0 < CL) :
    let F := naked ho e D.cov M.P u K w r
    (∀ X, IsPoly L 1 X → Regular (F X)) ∧
    globalZeroNorm L 1 14 (referenceRadius L e) F ≤ ENNReal.ofReal (isolatedPrice L * b * (CL*gbar)) := by
  intro F
  have hx : ∀ x ∈ ({y} : Finset Blk), x.lev = 0 := by simpa using hy₀
  have hz : IsPoly L 1 {parentY} := Wick.single_poly L (by simp [up,hy₀])
  have hp := T.joint_P H hk ha hg hc 1 y hy₀
  have hm := (weighted_regular H' hk ha hh hx hr hp).2
  have hb := weighted_zero H' hk ha hh hx hr hp
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (star_right H hk T hc 1 y hy₀)
  obtain ⟨hr',hj'⟩ := H.uncovered_bounds hk ha ho hg hc hz {y}
  have h₀ := hm.shrink ho (Wick.up_single L y) _ hd
  have hreg := h₀.mul hr'
  have he := naked_at (D := D) (M := M) (u := u) hy₀ hoff ho K r
  rw [centered_average H hk ha hh T hc H' hr hg hy₀ hat hmean] at he
  have hn (X) (hX : IsPoly L 1 X) (hne : X ≠ {parentY}) : F X = fun _ => 0 :=
    naked_off hX hoff ho K r hne
  constructor
  · intro X hX
    by_cases h : X = {parentY}
    · subst X; unfold F; rw [he]; exact hreg
    rw [hn X hX h]
    exact Regular.const _
  · let t := referenceRadius L e
    have ht : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h₂ := fieldJet_shrink_le ho hd (Wick.up_single L y) hm t 0
    rw [map_zero] at h₂
    refine (Wick.single_cost (h := t) (k := none) (p := 14) hn).trans ?_
    unfold F
    rw [he]
    refine (mul_le_mul_of_nonneg_left ((fieldJet_mul_le h₀ hr' ht 0).trans
      (mul_le_mul (h₂.trans hb) (hj' 0).2 zero_le zero_le)) zero_le).trans_eq ?_
    have h₁ := hr.nn
    simp only [isolatedPrice,polymerWeight,card_singleton,Nat.cast_one,mul_one,pow_one,
      norm_one,ENNReal.ofReal_one,one_mul]
    rw [show (2:ℝ)^(14:ℝ) = 2^14 by norm_num]
    conv_rhs =>
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat]
    ring

end
end ConformalPhi4.BMS.Joint
