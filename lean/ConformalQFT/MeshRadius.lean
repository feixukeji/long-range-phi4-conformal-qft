import ConformalQFT.MeshPotential

/-! Changing the radius in the finite derivative sum. The estimate is
carried through the regulator and the polymer weights in `ℝ≥0∞`. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal

variable {σ : ℕ} {hσ : 2 ≤ σ}

private lemma radius_coefficient {n j : ℕ} (hj : j ≤ n) {h h' : ℝ}
    (hh : 0 < h) (hh' : 0 < h') :
    ENNReal.ofReal (h'^j / j.factorial) ≤
      ENNReal.ofReal (max 1 ((h'/h)^n)) * ENNReal.ofReal (h^j / j.factorial) := by
  have hp : (h'/h)^j ≤ max 1 ((h'/h)^n) := by
    rcases le_total (h'/h) 1 with hle | hle
    · exact (pow_le_one₀ (by positivity) hle).trans (le_max_left ..)
    · exact (pow_le_pow_right₀ hle hj).trans (le_max_right ..)
  rw [div_pow, div_le_iff₀ (by positivity)] at hp
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hp (by positivity))

private lemma radius_field {X : Finset Blk} (n : ℕ) (κ : ℝ) {h h' : ℝ}
    (hh : 0 < h) (hh' : 0 < h') (K : BMS.Field σ hσ X → ℂ) :
    BMS.Order.fieldNorm n h' κ K ≤
      ENNReal.ofReal (max 1 ((h'/h)^n)) * BMS.Order.fieldNorm n h κ K := by
  unfold BMS.Order.fieldNorm
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun φ => ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  unfold BMS.Order.fieldJet
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (radius_coefficient (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hh hh') zero_le

theorem global_radius (n L i : ℕ) (p κ : ℝ) {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h')
    (R : ∀ X : Finset Blk, BMS.Field σ hσ X → ℂ) :
    BMS.Order.globalFieldNorm n L i p h' κ R ≤
      ENNReal.ofReal (max 1 ((h'/h)^n)) * BMS.Order.globalFieldNorm n L i p h κ R := by
  unfold BMS.Order.globalFieldNorm polymerNorm
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun X => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (radius_field n κ hh hh' (R X.val)) zero_le

theorem moving_radius (n L i : ℕ) (p κ : ℝ) {c b r : ℝ} (hc : 0 < c) (hb : 0 < b) (hr : 0 < r)
    (R : ∀ X : Finset Blk, BMS.Field σ hσ X → ℂ) :
    BMS.Order.globalFieldNorm n L i p (activityRadius c (b*r)) κ R ≤
      ENNReal.ofReal (max 1 (r^(-(n:ℝ)/4))) * BMS.Order.globalFieldNorm n L i p (activityRadius c b) κ R := by
  have he : (activityRadius c (b*r) / activityRadius c b)^n = r^(-(n:ℝ)/4) := by
    rw [activityRadius, activityRadius, Real.mul_rpow hb.le hr.le, ← mul_assoc,
      mul_div_cancel_left₀ _ (by positivity), ← Real.rpow_mul_natCast hr.le]
    congr 1
    ring
  rw [← he]
  exact global_radius n L i p κ (by unfold activityRadius; positivity)
    (by unfold activityRadius; positivity) R

end ConformalQFT.Lattice.Mesh
