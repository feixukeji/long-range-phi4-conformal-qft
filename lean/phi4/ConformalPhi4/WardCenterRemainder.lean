import ConformalPhi4.WardCenterVector

/-! Column estimates with real coefficients. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
variable {v : A.V Δ₀} {δ : ℝ} (hv : v ∈ A.physical Δ₀ δ)
  (H : A.Critical g m) (hr : A.WickReady) (hm : ModeReady P ε) (hL : (4096:ℝ)^9 ≤ P.L)
  (E : Operators A g m C B k Δ₀)
variable (hp : coordSmall P)

def amplitude (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (j : Wick.Power) : A.V Δ₀ →ₗ[ℝ] ℝ :=
  Wick.rate P.L ε j • A.realCoordinate g m k (powerMode j)

lemma scalar_mul (a b : ℝ) (x : A.V Δ₀) :
    (a*b) • x = b • (a • x) := by
  apply Subtype.ext; funext X φ
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,Complex.real_smul,Complex.ofReal_mul]
  ring

lemma scalar_diff (a : ℝ) (x y : A.V Δ₀) :
    a • x - a • y = a • (x-y) := by
  apply Subtype.ext; funext X φ
  simp only [Submodule.coe_smul_of_tower,Submodule.coe_sub,Pi.smul_apply,Pi.sub_apply,
    Complex.real_smul,mul_sub]

lemma amplitude_apply (j : Wick.Power) (v w : A.V Δ₀) :
    A.amplitude g m k j v • w =
      A.realCoordinate g m k (powerMode j) v • (Wick.rate P.L ε j • w) := by
  have he : A.amplitude g m k j v = Wick.rate P.L ε j * A.realCoordinate g m k (powerMode j) v := by
    rw [amplitude,LinearMap.smul_apply,smul_eq_mul]
  exact (congrArg (fun a : ℝ => a • w) he).trans (scalar_mul _ _ _)

lemma rate_limits (A : D.Dynamics P ε) (j : Wick.Power) :
    0 < Wick.rate P.L ε j ∧ Wick.rate P.L ε j ≤ 1 := by
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hL := zero_lt_one.trans P.L1
  unfold Wick.rate
  exact ⟨by positivity,pow_le_one₀ (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos P.L1.le (neg_nonpos.mpr hd))⟩

include H hm hv hp in
theorem Critical.amplitude_bound (k : ℕ) (j : Wick.Power) :
    ‖A.amplitude g m k j v‖ ≤ Wick.rate P.L ε j / 8 * A.combined v := by
  obtain ⟨h₁,_⟩ := rate_limits A j
  rw [amplitude,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos h₁]
  have h := H.coeff_small hv hm hp k (powerMode j)
  exact (mul_le_mul_of_nonneg_left h h₁.le).trans_eq (by ring)

include H hr hm hv hp in
theorem Critical.replace_power {j : Wick.Power} (x : Vector A g m (k+1) j) :
    ∃ r : A.V Δ₀, r.val = A.preData g m k Δ₀ 0 j ∧
    A.combined (A.amplitude g m k j v • r - A.amplitude g m k j v • x.val) ≤
      swapPrice P j * ε * A.combined v := by
  obtain ⟨r,he,hf,_⟩ := H.pre_input hr j (y := Δ₀) rfl origin_cube k
  have h₁ := H.change_atom hr j (y := Δ₀) rfl origin_cube x.eq he x.high hf
  have h₂ := (H.amplitude_bound hv hm hp k j).trans
    (mul_le_of_le_one_left (combined_nn v) (by linarith [(rate_limits A j).2]))
  refine ⟨r,he,?_⟩
  rw [scalar_diff,combined_smul,← neg_sub x.val,combined_neg,mul_comm]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg (swapPrice_pos _ _).le A.S.small.range.1.le)

include H hr hm hv hp in
theorem Critical.replace_unit (hs : UnitsSmall P ε) {u : A.V Δ₀}
    (hu : A.IsUnit g m (k+1) u) :
    ∃ r : A.V Δ₀, r.val = A.Pure Δ₀ (A.preWeight g m k) ∧
    A.combined (A.realCoordinate g m k .scalar v • r - A.realCoordinate g m k .scalar v • u) ≤
      unitSwap P * ε * A.combined v := by
  obtain ⟨r,he,h₁⟩ := H.change_unit hr hs hu
  have h₂ := (H.coeff_small hv hm hp k .scalar).trans
    (div_le_self (combined_nn v) (by norm_num))
  refine ⟨r,he,?_⟩
  rw [scalar_diff,combined_smul,← neg_sub u,combined_neg,mul_comm]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg (unitSwap_pos _).le A.S.small.range.1.le)

lemma chain_cost {v r u : A.V Δ₀} {b : ℝ} (hm : ModeReady P ε)
    (h₁ : A.combined (centerMain E v - r) ≤ 2*b*A.combined v)
    {a : ℝ} (h₂ : A.combined (r-u) ≤ a*ε*A.combined v) :
    A.combined (E.central v - u) ≤ (2*b + (freePrice B+a)*ε^(1/4:ℝ))*A.combined v := by
  have he := A.S.small.range.1
  have hs := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₃ : ε ≤ ε^(1/4:ℝ) := (Real.rpow_one ε).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge he hs (by norm_num))
  have ha : 0 ≤ a * A.combined v := by
    have h := (combined_nn _).trans h₂
    rw [mul_right_comm] at h
    exact nonneg_of_mul_nonneg_left h he
  rw [show E.central v - u = (E.central v - centerMain E v) +
    ((centerMain E v - r) + (r-u)) by abel]
  refine (combined_add _ _).trans ((add_le_add (central_error hm E v)
    ((combined_add _ _).trans (add_le_add h₁ h₂))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h₃ ha]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
