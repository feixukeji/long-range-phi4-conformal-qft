import ConformalPhi4.WardModeOrbit
import ConformalPhi4.WardModeEstimate

/-! The central scalar projections have a common cost selected before L.
Both the h and combined norms pay for the radius to the target degree. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open BMS.Projection FSp
variable (j : Mode) {v r s : A.V Δ₀}

def ModeReady (P : Plan N) (ε : ℝ) : Prop :=
  (P.A * ε ≤ 1 ∧ Volume.vacuumBudget P * ε ≤ Real.log 2) ∧
    P.starCost * ε^(9/4:ℝ) ≤ ε^2

open Topology in
theorem mode_ready (P : Plan N) : ∀ᶠ ε in 𝓝[>] 0, ModeReady P ε := by
  filter_upwards [Volume.vacuum_small P,eventually_power_le P.starCost one_pos
    (by norm_num : (2:ℝ) < 9/4)] with ε h₁ h₂
  exact ⟨h₁,by simpa using h₂⟩

lemma ref_one (A : D.Dynamics P ε) : 1 ≤ A.S.rg.t :=
  Real.one_le_rpow P.L1.le (by linarith [A.S.small.range.1] : (0:ℝ) ≤ (3+ε)/4)

lemma live_one (A : D.Dynamics P ε) (h : ModeReady P ε) : 1 ≤ A.S.rg.h := by
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₁ : (A.S.rg.t/A.S.rg.h)^9 ≤ 1 :=
    A.S.ratio.trans (h.2.trans (pow_le_one₀ hε.le hε'))
  by_contra! ht
  have h₂ : 1 < A.S.rg.t/A.S.rg.h :=
    (one_lt_div A.radius_pos).mpr (ht.trans_le A.ref_one)
  exact h₁.not_gt (one_lt_pow₀ h₂ (by decide))

lemma mixed_bound (v : A.V y) (h : ModeReady P ε) :
    A.mixInput v ≤ 2 * A.combined v := by
  have hh := mul_le_mul_of_nonneg_right h.2 (apply_nonneg Anchored.size v)
  unfold combined mixInput
  rw [two_mul]
  exact add_le_add (le_max_left _ _) (hh.trans (le_max_right _ _))

def modePrice (K₁ K₀ : ℝ) := 1 + (totalPrice K₁).toReal * (1+2*K₀)

lemma modePrice_pos (P : Plan N) : 0 < modePrice N.K₁ P.K₀ := by
  have h := P.kp
  unfold modePrice; positivity

lemma modePrice_bounds (P : Plan N) :
    totalPrice N.K₁ ≤ ENNReal.ofReal (modePrice N.K₁ P.K₀) ∧
    totalPrice N.K₁ * ENNReal.ofReal P.K₀ * 2 ≤ ENNReal.ofReal (modePrice N.K₁ P.K₀) := by
  have hk := P.kp
  have h : (totalPrice N.K₁).toReal * (1+2*P.K₀) ≤ modePrice N.K₁ P.K₀ :=
    le_add_of_nonneg_left zero_le_one
  have h₀ := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (totalPrice_fin _)] at h₀
  refine ⟨(le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr
    (by linarith : 1 ≤ 1+2*P.K₀))).trans h₀,?_⟩
  rw [mul_assoc,← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul hk.le]
  exact (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by linarith :
    P.K₀*2 ≤ 1+2*P.K₀)) zero_le).trans h₀

lemma weighted_real {r a : ℝ} {c : ℂ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hc : scaledCost j P.L r c ≤ ENNReal.ofReal a) :
    (P.L:ℝ)^5 * (r^j.degree * ‖c‖) ≤ a := by
  apply (ENNReal.ofReal_le_ofReal_iff ha).mp
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  exact hc

theorem Critical.coordinate_cost (H : A.Critical g m) (h : ModeReady P ε)
    (k : ℕ) (v : A.V Δ₀) :
    let a := A.coordinate g m k j v
    let U := modePrice N.K₁ P.K₀
    (P.L:ℝ)^5 * (A.S.rg.h^j.degree * ‖a‖) ≤ U * Anchored.size v ∧
    (P.L:ℝ)^5 * (A.S.rg.t^j.degree * ‖a‖) ≤ U * A.combined v := by
  intro a U
  have hdim : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hct : |ctAt P.L ε A.J.D.cov| ≤ N.K₁ := by
    rw [ctAt,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      P.L1.le (by linarith))).trans A.J.cp_bound
  have hfin : starSize A 0 (A.representative v) ≠ ⊤ := by
    unfold starSize; rw [rep_eq]; exact (Anchored.spec v).star
  obtain ⟨hf,ht⟩ := coordinate_bounds A.local_est P.κp.le A.alpha_nonneg (A.live_one h) P.odd
    A.S.pos (H.couplings h.1.1 k) (Volume.vacuum_bound H h.1.1 h.1.2 k)
    (A.representative v) ((rep_size v).symm.trans_ne ENNReal.ofReal_ne_top)
    hfin A.ref_one hct j
  have hU : 0 < U := modePrice_pos P
  have hn : 0 ≤ A.combined v := (apply_nonneg Anchored.starNorm v).trans (le_max_left _ _)
  obtain ⟨h₁,h₂⟩ := modePrice_bounds P
  constructor
  · refine weighted_real (P := P) j A.radius_pos.le (mul_nonneg hU.le (apply_nonneg _ _)) (hf.trans ?_)
    rw [ENNReal.ofReal_mul hU.le,rep_size]
    exact mul_le_mul_of_nonneg_right h₁ zero_le
  · refine weighted_real (P := P) j (zero_le_one.trans A.ref_one) (mul_nonneg hU.le hn) (ht.trans ?_)
    have hb := ENNReal.ofReal_le_ofReal (mixed_bound v h)
    rw [mix_eq,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hb
    have hm := (add_le_add (le_refl (starSize A 0 (A.representative v)))
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal A.S.ratio)
        (show 0 ≤ fieldSize A 0 (A.representative v) from zero_le))).trans hb
    refine (mul_le_mul_of_nonneg_left hm zero_le).trans ?_
    rw [← mul_assoc,ENNReal.ofReal_mul hU.le]
    exact mul_le_mul_of_nonneg_right h₂ zero_le

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
