import ConformalPhi4.WardMovingCoefficients

/-! Weighted sums of real constant and first-order coefficients.
Each term retains the weight of its own cover. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
open Volume Wick EndPoint
variable {X Y Z : Finset Blk} {K : Family A}
  (H : A.Critical g m) (hr : A.WickReady) (hu : UnitsSmall P ε)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (h₈ : X.card ≤ 8)
variable (hm : ModeReady P ε) (hy : y.lev = 0) (odd : Bool)
  {v : A.V y} (hv : RealData v.val)
open BMS.Reality (RealData)

def movingCoeff (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (odd : Bool) (v : A.V y) (X) :=
  (pick odd (A.averageData v X) (A.fineV g m k X)).re

def movingPrice (P : Plan N) := 1 + linearPrice.toReal * (1+2*P.K₀)

lemma movingPrice_pos (P : Plan N) : 0 < movingPrice P := by
  have := P.kp
  unfold movingPrice; positivity

lemma movingPrice_bounds (P : Plan N) :
    linearPrice ≤ ENNReal.ofReal (movingPrice P) ∧
    linearPrice * ENNReal.ofReal P.K₀ * 2 ≤ ENNReal.ofReal (movingPrice P) := by
  have hk := P.kp
  have h₀ := ENNReal.ofReal_le_ofReal (show linearPrice.toReal * (1+2*P.K₀) ≤ movingPrice P
    from le_add_of_nonneg_left zero_le_one)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal linearPrice_fin] at h₀
  refine ⟨(le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr
    (by linarith : 1 ≤ 1+2*P.K₀))).trans h₀,?_⟩
  rw [mul_assoc,← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul hk.le]
  exact (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by linarith :
    P.K₀*2 ≤ 1+2*P.K₀)) zero_le).trans h₀

include hv in
lemma moving_real (g m : ℝ) (k : ℕ) (X : Finset Blk) :
    (A.movingCoeff g m k odd v X : ℂ) = pick odd (A.averageData v X) (A.fineV g m k X) := by
  have hr := A.input_real g m k
  have hw : RealData (fun X => A.representative v X) := by rw [rep_eq]; exact hv
  have ht : RealData (A.fineV g m k) := fun _ _ => potential_real
    (Complex.conj_eq_iff_im.mpr hr.1) (Complex.conj_eq_iff_im.mpr hr.2.1) _ _ _
  have hf : RealData (A.averageData v) := Reality.average hw A.J.M.P
  apply Complex.conj_eq_iff_re.mp
  cases odd
  · exact match_real (hf X) (ht X)
  · exact first_real (hf X) (ht X)

def spent (P : Plan N) (y : Blk) (a : Finset Blk → ℝ) (r : ℝ) :=
  ∑ X ∈ Flow.sm P.L y, boxPower P (cover P.L X) * (r * |a X|)

lemma spent_le {a : Finset Blk → ℂ} {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (ha : ∑ X ∈ Flow.sm P.L y, polymerWeight P.L 0 (cover P.L X) *
      (ENNReal.ofReal r * ENNReal.ofReal ‖a X‖) ≤ ENNReal.ofReal t) :
    spent P y (fun X => (a X).re) r ≤ t := by
  apply (ENNReal.ofReal_le_ofReal_iff ht).mp
  unfold spent
  rw [ENNReal.ofReal_sum_of_nonneg (fun X _ =>
    mul_nonneg (boxPower_pos _ _).le (mul_nonneg hr (abs_nonneg _)))]
  refine le_trans (sum_le_sum fun X _ => ?_) ha
  rw [ENNReal.ofReal_mul (boxPower_pos _ _).le,ENNReal.ofReal_mul hr,boxPower_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)) zero_le) zero_le

include H hm hy in
theorem Critical.moving_price (k : ℕ) (v : A.V y) :
    let a := A.movingCoeff g m k odd v
    spent P y a (radius odd A.S.rg.h) ≤ movingPrice P * Anchored.size v ∧
    spent P y a (radius odd A.S.rg.t) ≤ movingPrice P * A.combined v := by
  have hfin : starSize A 0 (A.representative v) ≠ ⊤ := by
    unfold starSize; rw [rep_eq]; exact (Anchored.spec v).star
  obtain ⟨hf,ht⟩ := moving_cost A.local_est P.κp.le A.alpha_nonneg (A.live_one hm) P.odd
    (Volume.vacuum_bound H hm.1.1 hm.1.2 k)
    (A.representative v) ((rep_size v).symm.trans_ne ENNReal.ofReal_ne_top) hfin hy odd
  have hU := movingPrice_pos P
  obtain ⟨h₁,h₂⟩ := movingPrice_bounds P
  let a (X) := pick odd (A.averageData v X) (A.fineV g m k X)
  have hr {r : ℝ} (h : 1 ≤ r) : 0 ≤ radius odd r := by cases odd <;> simp [radius] <;> linarith
  constructor
  · refine spent_le (a := a) (hr (A.live_one hm)) (mul_nonneg hU.le (apply_nonneg _ _)) (hf.trans ?_)
    rw [ENNReal.ofReal_mul hU.le,rep_size]
    exact mul_le_mul_of_nonneg_right h₁ zero_le
  · refine spent_le (a := a) (hr A.ref_one) (mul_nonneg hU.le (combined_nn v)) (ht.trans ?_)
    have hb := ENNReal.ofReal_le_ofReal (mixed_bound v hm)
    rw [mix_eq,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hb
    have hh := (add_le_add (le_refl (starSize A 0 (A.representative v)))
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal A.S.ratio)
        (show 0 ≤ fieldSize A 0 (A.representative v) from zero_le))).trans hb
    refine (mul_le_mul_of_nonneg_left hh zero_le).trans ?_
    rw [← mul_assoc,ENNReal.ofReal_mul hU.le]
    exact mul_le_mul_of_nonneg_right h₂ zero_le

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
