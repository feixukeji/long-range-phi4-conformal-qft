import ConformalPhi4.WardPairLine

/-! A single real noise factor for the first insertion. This includes
the contribution at zero source. -/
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
open Source FluctuationLaw
variable {j : E3 → ℝ} {R : ℝ}

def factorCost (K R : ℝ) := Real.sqrt (2*((Real.sqrt (sourcePrice K R) * R)^2) + 2)

lemma factorCost_pos (K R : ℝ) : 0 < factorCost K R := by
  unfold factorCost; positivity

theorem factor_noise (M : FluctuationLaw D) (hj : Ward1.BC j) (ht : (∫ x, |j x|) ≤ R) :
    Noise M.P (factor M.P (smearSource j) 1) (factorCost K₁ R) := by
  have := M.probability
  let f := factor M.P (smearSource j) 1
  let u := err M.P (smearSource j) 1
  have h := (source_noise M hj ht).1
  have he : f = u + fun _ => 1 := by funext ζ; simp [f,u,err]
  have hm : Measurable f := by rw [he]; exact h.meas.add measurable_const
  have hi : MemLp f 2 M.P := by rw [he]; exact h.mem.add (memLp_const _)
  refine ⟨hm,hi,(factorCost_pos _ _).le,?_⟩
  have hh : Integrable (fun ζ => 2 * (u ζ)^2 + 2) M.P :=
    (h.mem.integrable_sq.const_mul _).add (integrable_const _)
  have hp (ζ) : f ζ ^ 2 ≤ 2 * (u ζ)^2 + 2 := by rw [he,Pi.add_apply]; nlinarith [sq_nonneg (u ζ-1)]
  refine (integral_mono hi.integrable_sq hh hp).trans ?_
  erw [integral_add (h.mem.integrable_sq.const_mul (2:ℝ)) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul,factorCost,Real.sq_sqrt (by positivity)]
  have hn : 0 ≤ ∫ x, |j x| := integral_nonneg fun _ => abs_nonneg _
  exact add_le_add (mul_le_mul_of_nonneg_left (h.sq.trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)) 2))
    zero_le_two) le_rfl

include H hk ha hh hc H' hg hK hw hy hF hW in
theorem raw_factor (hj : Ward1.BC j) :
    let r := err M.P (smearSource j) 1
    raw ho e D.cov M.P u K w (factor M.P (smearSource j) 1) =
      push L e D.cov M.P u (T.J 1) (slope ho e D.cov M.P u K w r) 1 - T.output 0 := by
  intro r
  have hr := (source_noise M hj le_rfl).1
  have hr' : At (up (L := L) y) (slope ho e D.cov M.P u K w r) :=
    slope_off H hk ha hh hc H' hr hg hK hw hy hF hW ho
  have he (ζ) : (factor M.P (smearSource j) 1 ζ : ℂ) =
      1 * ((fun _ : Sm => (1:ℝ)) ζ : ℂ) + 1 * (r ζ:ℂ) := by simp [r,err]
  have eq : raw ho e D.cov M.P u K w (factor M.P (smearSource j) 1) =
      response T (fun _ => 1) + response T r := by
    rw [raw_eq T]
    funext X φ
    rw [response_linear H hk ha hh T hc H' (no_noise M) hg hK hw hy hF hW hr he X φ]
    simp [r]
  rw [eq,response_one,response_at T hr',StepLine.marked]
  abel

end
end ConformalPhi4.BMS.Joint
