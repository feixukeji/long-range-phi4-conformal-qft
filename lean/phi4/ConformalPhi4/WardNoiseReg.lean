import ConformalPhi4.WardNoiseDom

/-! B1 for products with one source density. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
local notation "V" => Field σ hσ X
local notation "R" => restrictSmooth σ hσ X
variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A (2*κ) (2*κ') c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
  (hx : ∀ x ∈ X, x.lev = 0)
  {r : Sm → ℝ} {b : ℝ} (hr : Noise M.P r b)

lemma strength_double (L : ℕ) (e t : ℝ) :
    fluctuationStrength L e (2*t) = 2 * fluctuationStrength L e t := by
  unfold fluctuationStrength; ring

include H hk ha hx hr in
lemma Noise.local :
    Integrable (fun ζ => |r ζ| * largeReg (2*κ) (R ζ)) M.P := by
  have hα : 0 ≤ fluctuationStrength L e (2*κ') := by rw [strength_double]; positivity
  have h₁ := H.largeReg_double (by positivity) hx hα
  have h₂ : Integrable (fun ζ => (largeReg (2*κ) (R ζ))^2) M.P := by
    have he (ζ : V) : (largeReg (2*κ) ζ)^2 = largeReg (2*(2*κ)) ζ := by
      rw [largeReg,largeReg,pow_two,← Real.exp_add]; congr 1; ring
    simp only [he]
    exact h₁
  exact (Source.weighted hr.mem hr.sq (G := fun ζ => largeReg (2*κ) (R ζ)) (fun _ => (Real.exp_pos _).le) h₂ le_rfl).1

include H hx hr in
theorem Noise.joint (φ : V) :
    let a := fun ζ => jointReg κ (fluctuationStrength L e κ') (R ζ) φ
    Integrable (fun ζ => |r ζ| * a ζ) M.P ∧
      (∫ ζ, |r ζ| * a ζ ∂M.P) ≤ b * (2^X.card * largeReg (3*κ) φ) := by
  intro a
  have h := H.regulator X 0 hx φ
  have he (ζ) : (a ζ)^2 = jointReg (2*κ) (fluctuationStrength L e (2*κ')) (R ζ) φ := by
    rw [strength_double,← jointReg_half_sq]
    simp [a]
  have hi : Integrable (fun ζ => (a ζ)^2) M.P := by simp only [he]; exact h.2.2.1
  have ht : (∫ ζ, (a ζ)^2 ∂M.P) ≤ (2^X.card * largeReg (3*κ) φ)^2 := by
    simp only [he]
    refine h.2.2.2.2.2.trans ?_
    rw [mul_pow,show (largeReg (3*κ) φ)^2 = largeReg (3*(2*κ)) φ by
      rw [largeReg,largeReg,pow_two,← Real.exp_add]; congr 1; ring]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ one_le_two) (by decide : (2:ℕ) ≠ 0)) (Real.exp_pos _).le
  have h₁ (ζ) : 0 ≤ a ζ := by unfold a jointReg fluctReg largeReg; positivity
  have h₂ := Source.weighted hr.mem hr.sq h₁ hi ht
  rw [Real.sqrt_sq hr.nn,Real.sqrt_sq (by unfold largeReg; positivity)] at h₂
  exact h₂

end
end ConformalPhi4.BMS.Joint
