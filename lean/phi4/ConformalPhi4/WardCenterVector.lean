import ConformalPhi4.WardCenterBound

/-! Source-free operator error and projected scalars on the physical
subspaces. The small coefficient follows from the single-block weight. -/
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

def coordSmall (P : Plan N) := 8 * modePrice N.K₁ P.K₀ ≤ (P.L:ℝ)^5

include H hm hv in
theorem Critical.coeff_small (hp : coordSmall P) (k : ℕ) (j : Mode) :
    ‖A.realCoordinate g m k j v‖ ≤ A.combined v / 8 := by
  have hb := (H.coordinate_cost j hm k v).2
  have h₀ := (physical_iff v).mp hv
  rw [← coordinate_real g m k j v h₀.1,Complex.norm_real] at hb
  have h₁ := one_le_pow₀ A.ref_one (n := j.degree)
  have h₂ := (mul_le_mul_of_nonneg_right hp (norm_nonneg (A.realCoordinate g m k j v))).trans
    ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (norm_nonneg (A.realCoordinate g m k j v)) h₁) (by positivity : 0 ≤ (P.L:ℝ)^5)).trans hb)
  apply le_of_mul_le_mul_left _ (modePrice_pos P)
  linarith only [h₂]

def freePrice (B : ℝ) := 2*|B|

include E hm in
theorem central_error (v : A.V Δ₀) :
    A.combined (E.central v - centerMain E v) ≤
      freePrice B * ε^(1/4:ℝ) * A.combined v := by
  have he := A.S.small.range.1
  have hs := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₁ : ε ≤ ε^(1/4:ℝ) := (Real.rpow_one ε).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge he hs (by norm_num))
  rw [Operators.central,centerMain,LinearMap.comp_apply,LinearMap.comp_apply,← map_sub,
    combined_move,freePrice]
  apply max_le
  · refine (E.err_star v).trans ?_
    have ht := mul_le_mul (mul_le_mul (le_abs_self B) h₁ he.le (abs_nonneg _))
      (mixed_bound v hm) (mix_nonneg v) (by positivity)
    exact ht.trans_eq (by ring)
  · have hb := (E.err_h v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)) (apply_nonneg _ _))
    refine (mul_le_mul_of_nonneg_left hb (sq_nonneg ε)).trans ?_
    have ht : ε^2 * Anchored.size v ≤ A.combined v := le_max_right _ _
    have hp : 0 ≤ |B| * ε^(1/4:ℝ) := by positivity
    linarith only [mul_le_mul_of_nonneg_left ht hp,mul_nonneg hp (combined_nn v)]

structure Vector (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (j : Wick.Power) where
  val : A.V Δ₀
  eq : val.val = A.wickData g m k Δ₀ 0 j
  high : ε * Anchored.size val ≤ vectorH P j
  low : Anchored.starNorm val ≤ vectorT P

theorem Vector.mem {j : Wick.Power} (v : Vector A g m k j) :
    v.val ∈ A.physical Δ₀ j.sign := wick_mem j v.eq

include H hr in
theorem Critical.vector (k : ℕ) (j : Wick.Power) : Nonempty (Vector A g m k j) := by
  obtain ⟨v,hv,hh,ht⟩ := H.wick_input hr.2.2 j (y := Δ₀) rfl origin_cube k
  exact ⟨⟨v,hv,hh,ht⟩⟩

include H hr E in
theorem Critical.vector_step {j : Wick.Power} (x : Vector A g m k j) (w : Vector A g m (k+1) j) :
    A.combined (E.central x.val - Wick.rate P.L ε j • w.val) ≤ columnPrice P C B j * ε := by
  let w' := A.move (parent_origin P).symm w.val
  have he : w'.val = A.wickData g m (k+1) (parentMark P.L Δ₀) ((P.L:ℝ)⁻¹ • (0:E3)) j := by
    unfold w'
    rw [move_val,smul_zero,parent_origin P,w.eq]
  have hh : ε * Anchored.size w' ≤ vectorH P j :=
    (congrArg (ε * ·) (move_size (parent_origin P).symm w.val).1).trans_le w.high
  have hw : A.move (parent_origin P) w' = w.val := by
    apply Subtype.ext; rw [move_val]; exact move_val _ _
  rw [Operators.central,LinearMap.comp_apply,← hw,← map_smul,← map_sub,combined_move]
  exact H.wick_column j rfl origin_cube E x.eq he hr x.high x.low hh

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
