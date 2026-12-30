import ConformalPhi4.WardCenterGap

/-! With the mixed norm, changing the one-block weight costs O_L(ε).
The high-field part uses only the crude individual bounds. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Wick
variable (H : A.Critical g m) (hr : A.WickReady)
  (j : Power) {z : E3} (hy : y.lev = 0) (hz : z ∈ cube y.pos)

theorem combined_single {a b : ℝ} {v w : A.V y} (hb : 0 ≤ b)
    (hf : ε * Anchored.size v ≤ a) (hg : ε * Anchored.size w ≤ a)
    (hn : ∀ X, X ≠ {y} → v.val X = w.val X)
    (ht : zeroFieldNorm A.S.rg.t (fun φ => v.val {y} φ - w.val {y} φ) ≤ ENNReal.ofReal (b * ε^2)) :
    A.combined (v-w) ≤ ((P.L:ℝ)^5*b + 2*a)*ε := by
  have hε := A.S.small.range.1
  have he := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have ha := (mul_nonneg hε.le (apply_nonneg Anchored.size v)).trans hf
  unfold combined
  rw [add_mul]
  apply max_le
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [Anchored.star_eq]
    have h (X) (_ : IsPoly P.L 0 X) (hx : X ≠ {y}) : (v-w).val X = fun _ => 0 := by
      change v.val X - w.val X = _
      rw [hn X hx,sub_self]; rfl
    refine (single_cost (h := A.S.rg.t) (k := none) (p := 0) h).trans
      ((mul_le_mul_of_nonneg_left ht zero_le).trans ?_)
    rw [show polymerWeight P.L 0 {y} = ENNReal.ofReal ((P.L:ℝ)^5) by simp [polymerWeight],
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      linarith only [mul_le_mul_of_nonneg_left (show ε^2 ≤ ε by nlinarith)
        (show 0 ≤ (P.L:ℝ)^5*b by positivity)])
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    linarith only [mul_le_mul_of_nonneg_left (map_sub_le_add Anchored.size v w) (sq_nonneg ε),
      mul_le_mul_of_nonneg_left (add_le_add hf hg) hε.le]

def swapPrice (P : Plan N) (j : Power) :=
  (P.L:ℝ)^5 * (ceiling N.K₁ ((P.L:ℝ)^4) * changePrice P) + 2 * vectorH P j

lemma swapPrice_pos (P : Plan N) (j : Power) : 0 < swapPrice P j := by
  have hh := (vector_pos P j).1
  have ha := ceiling_pos N.kp.le (by positivity : (0:ℝ) ≤ (P.L:ℝ)^4)
  have hc := changePrice_pos P
  unfold swapPrice; positivity

include H hr hy hz in
theorem Critical.change_atom {v w : A.V y}
    (hv : v.val = A.wickData g m (k+1) y z j) (hw : w.val = A.preData g m k y z j)
    (hf : ε * Anchored.size v ≤ vectorH P j) (hg : ε * Anchored.size w ≤ vectorH P j) :
    A.combined (v-w) ≤ swapPrice P j * ε := by
  have ha := ceiling_pos N.kp.le (by positivity : (0:ℝ) ≤ (P.L:ℝ)^4)
  have hc := changePrice_pos P
  refine combined_single (b := ceiling N.K₁ ((P.L:ℝ)^4) * changePrice P)
    (by positivity) hf hg ?_ ?_
  · intro X hx
    rw [hv,hw,wickData,preData,off hx,off hx]
  · let B := A.trace_bound (X := {y}) (i := 0) (by simpa using hy)
    let f := poly (hσ := A.S.rg.hσ) (anchor y) z j ((A.J.D.C : E3 → ℝ) 0)
    let U := A.physicalWeight g m (k+1) y
    let V := A.preWeight g m k y
    have hU : Regular U := (B.potential_regular MeasurableSet.univ _ _ _).neg.exp
    have hV : Regular V := (B.potential_regular MeasurableSet.univ _ _ _).neg.exp
    have hp : Regular f := regular (anchor y) hz j B _
    have ht := zero_lt_one.trans_le A.ref_one
    have he := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
    have heq : (fun φ => v.val {y} φ - w.val {y} φ) = fun φ => f φ * (U φ - V φ) := by
      funext φ
      rw [hv,hw,wickData,preData,at_anchor,at_anchor,mul_sub]
      rfl
    rw [heq,mul_assoc,ENNReal.ofReal_mul ha.le]
    have hb := (Wick.budget (anchor y) hz j B _ ht).zero.trans (reference_cost P.L1.le he A.c_bound j)
    exact (fieldJet_mul_le hp (hU.sub hV) ht.le 0).trans
      (mul_le_mul hb (H.gap_star hr hy k) zero_le zero_le)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
