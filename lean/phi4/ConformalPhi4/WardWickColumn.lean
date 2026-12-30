import ConformalPhi4.WardWickOrbit

/-! The actual Wick columns of the autonomous linear maps, at a
specified point of the block. No change of representative is required. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open BMS.Wick
variable (H : A.Critical g m) (he : P.A*ε ≤ 1)
  (j : Power) {z : E3} (hy : y.lev = 0) (hz : z ∈ cube y.pos)
variable (E : Operators A g m C B k y)
  {v : A.V y} {w : A.V (parentMark P.L y)}
  (hv : v.val = wickData A g m k y z j)
  (hw : w.val = wickData A g m (k+1) (parentMark P.L y) ((P.L:ℝ)⁻¹ • z) j)

def combined (A : D.Dynamics P ε) {y : Blk} (v : A.V y) :=
  max (Anchored.starNorm v) (ε^2 * Anchored.size v)

def columnPrice (P : Plan N) (C B : ℝ) (j : Power) :=
  (|C| + 1) * vectorH P j +
    (|B| * (vectorT P + P.starCost * vectorH P j) + vectorPrice P j)

lemma columnPrice_pos (P : Plan N) (C B : ℝ) (j : Power) : 0 < columnPrice P C B j := by
  obtain ⟨hh,ht⟩ := vector_pos P j
  have h := vectorPrice_pos P j
  have hn := N.hi_pos
  have hc := P.cp
  unfold columnPrice Plan.starCost; positivity

lemma starCost_nn (P : Plan N) : 0 ≤ P.starCost := by
  have hc := P.cp
  have hn := N.hi_pos
  unfold Plan.starCost; positivity

lemma mix_cost (v : A.V y) (hf : ε * Anchored.size v ≤ vectorH P j)
    (ht : Anchored.starNorm v ≤ vectorT P) :
    A.mixInput v ≤ vectorT P + P.starCost * vectorH P j := by
  have ha := A.S.small.range.1
  have hb := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₁ : ε^(9/4:ℝ) ≤ ε :=
    (Real.rpow_le_rpow_of_exponent_ge ha hb (by norm_num : (1:ℝ) ≤ 9/4)).trans_eq (Real.rpow_one _)
  unfold mixInput
  rw [mul_assoc]
  exact add_le_add ht (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right h₁ (apply_nonneg _ _)).trans hf) (starCost_nn P))

variable (hr : A.WickReady)

include H E hy hz hv hw hr in
theorem Critical.wick_column (hf : ε * Anchored.size v ≤ vectorH P j)
    (ht : Anchored.starNorm v ≤ vectorT P) (hf' : ε * Anchored.size w ≤ vectorH P j) :
    A.combined (E.free v - rate P.L ε j • w) ≤ columnPrice P C B j * ε := by
  have hε := A.S.small.range.1
  have h₀ := mix_cost j v hf ht
  have h₁ := vectorPrice_pos P j
  obtain ⟨h₂,h₃⟩ := vector_pos P j
  have h₄ := starCost_nn P
  unfold combined columnPrice
  rw [add_mul]
  apply max_le
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hs := H.main_column j hy hz E hv hw hr
    have he : E.free v - rate P.L ε j • w = (E.free v - E.main v) +
        (E.main v - rate P.L ε j • w) := by abel
    rw [he,add_mul]
    refine (map_add_le_add _ _ _).trans (add_le_add ((E.err_star v).trans ?_) hs)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self B) h₀ (mix_nonneg _) (abs_nonneg _)) hε.le
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hs : ‖rate P.L ε j‖ ≤ 1 := by
      have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
      unfold rate
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos P.L1.le (neg_nonpos.mpr hd))
    refine (mul_le_mul_of_nonneg_left (map_sub_le_add _ _ _) (sq_nonneg ε)).trans ?_
    rw [map_smul_eq_mul]
    have hm := (E.free_h v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg _ _))
    have hn := mul_le_of_le_one_left (apply_nonneg Anchored.size w) hs
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hm hn) (sq_nonneg ε),
      mul_le_mul_of_nonneg_left hf (show 0 ≤ ε*|C| by positivity),
      mul_le_mul_of_nonneg_left hf' hε.le]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
