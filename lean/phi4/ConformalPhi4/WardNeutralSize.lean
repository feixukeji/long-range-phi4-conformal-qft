import ConformalPhi4.WardHoleReal
import ConformalPhi4.WardInitialIterate
import ConformalPhi4.WardTransportSeries

/-! The one-block weight in the terminal evaluation and in the scalar
projection. Both bounds retain the inverse fifth power. -/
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
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

def blockCost (P : Plan N) := (P.L:ℝ)^5

lemma block_big (P : Plan N) : 8 ≤ blockCost P := eight P
lemma block_pos (P : Plan N) : 0 < blockCost P := by linarith [block_big P]

include F in
lemma block_read {w : Finset Blk → ℂ} (hw : EndBound w) (v : A.RealV) :
    blockCost P * |terminalMap A hw v| ≤ 2 * Anchored.size v.val := by
  let u := v.val
  let b := blockCost P
  have hb : 2 ≤ b := le_trans (by norm_num) (block_big P)
  have hp : 0 < b := block_pos P
  have hs := weight_sum (y := Δ₀) rfl u hp.le (le_rfl : b ≤ (P.L:ℝ)^5)
  have hh (X) : ‖(b:ℂ) * (u.val X 0 * w X)‖ ≤ 2 * weightAt b u X := by
    by_cases hn : u.val X 0 = 0
    · simp [weightAt,hn]
    have hX := (anchored_zero u hn).1
    have hc : b * 2^X.card ≤ 2 * b^X.card := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hX.1.1).ne'
      rw [hi,pow_succ,pow_succ]
      exact (show b * (2^i * 2) = 2 * (2^i * b) by ring).trans_le
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hb i) hp.le) zero_le_two)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,norm_mul,mul_comm ‖u.val X 0‖,
      weightAt,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hw X hX.2) hp.le).trans hc) (norm_nonneg _)
  have hq := hs.1.mul_left 2
  have hi := Summable.of_norm_bounded hq hh
  have ht := (norm_tsum_le_tsum_norm hi.norm).trans (hi.norm.tsum_le_tsum hh hq)
  rw [tsum_mul_left,tsum_mul_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at ht
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hp.le).trans (ht.trans ?_)
  exact mul_le_mul_of_nonneg_left (hs.2.trans (star_le F.small u)) zero_le_two

lemma scalar_scaled (k : ℕ) (v : A.RealV) :
    blockCost P * |F.scalarR k v| ≤ scalarPrice P * Anchored.size v.val := by
  let b := blockCost P
  let a := Anchored.size v.val / b
  have hb := block_pos P
  have h : |F.scalarR k v| ≤ scalarPrice P * a := by
    rw [scalarR_apply]
    let x := ctAt P.L ε A.J.D.cov
    have hdim : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
    have hct : |x| ≤ N.K₁ := by
      unfold x
      rw [ctAt,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
        P.L1.le (by linarith))).trans A.J.cp_bound
    rw [scalar_value]
    apply scalar_num (P := P) (c := fun j => A.realCoordinate g m k j v.val) hct
    intro j
    rw [coordinate_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold a b
    rw [← mul_div_assoc,le_div_iff₀ hb,mul_comm]
    refine (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (A.live_one F.small) (n := j.degree))) hb.le).trans ?_
    exact (F.critical.coordinate_cost j F.small k v.val).1
  refine (mul_le_mul_of_nonneg_left h hb.le).trans_eq ?_
  unfold a b
  rw [mul_left_comm,mul_div_cancel₀ _ hb.ne']

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics

