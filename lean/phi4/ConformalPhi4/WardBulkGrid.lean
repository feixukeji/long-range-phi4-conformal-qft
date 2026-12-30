import ConformalPhi4.WardBulkDepth

/-! A summable majorant on the lattice of the observation scale. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}
open Dichotomy
namespace Initial

def gridPoint (z : Fin 3 → ℤ) := euclid (fun i => (z i:ℝ))

def annulusIndex (z : Fin 3 → ℤ) := ⌊‖gridPoint z‖⌋₊

lemma annulus_box {z : Fin 3 → ℤ} {n : ℕ} (hz : annulusIndex z = n) :
    z ∈ box 0 (n+1) := by
  refine mem_box.mpr fun i => ?_
  rw [Pi.zero_apply,sub_zero]
  have h₁ : |(z i:ℝ)| ≤ ‖gridPoint z‖ := PiLp.norm_apply_le (gridPoint z) i
  have h₂ := Nat.lt_floor_add_one ‖gridPoint z‖
  unfold annulusIndex at hz
  rw [hz] at h₂
  exact_mod_cast (h₁.trans h₂.le)

lemma grid_exp {t : ℝ} (ht : 0 < t) :
    Summable fun z : Fin 3 → ℤ => Real.exp (-t*‖gridPoint z‖) := by
  let b (n : ℕ) := 27 * Real.exp t * ((↑(n+1:ℕ):ℝ)^3 * Real.exp (-t * (↑(n+1:ℕ):ℝ)))
  have hb : Summable b :=
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 3 ht)).mul_left _
  have hn (n) : 0 ≤ b n := by unfold b; positivity
  refine summable_of_sum_le (fun z => (Real.exp_pos _).le) (c := ∑' n, b n) fun s => ?_
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image annulusIndex) (g := annulusIndex)
    (fun _ h => mem_image_of_mem _ h)]
  refine le_trans (sum_le_sum fun n _ => ?_) (hb.sum_le_tsum (s.image annulusIndex) (fun n _ => hn n))
  let u := s.filter fun z => annulusIndex z = n
  have hu : u ⊆ box 0 (n+1) := fun _ h => annulus_box (mem_filter.mp h).2
  have hc : (u.card:ℝ) ≤ (3*((n:ℝ)+1))^3 := by
    have h' := card_le_card hu
    rw [card_box] at h'
    exact_mod_cast (h'.trans (Nat.pow_le_pow_left (by omega : 2*(n+1)+1 ≤ 3*(n+1)) 3))
  refine le_trans (sum_le_sum (g := fun _ => Real.exp (-t*(n:ℝ))) fun z hz => ?_) ?_
  · apply Real.exp_monotone
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
    rw [← (mem_filter.mp hz).2]
    exact Nat.floor_le (norm_nonneg _)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_
  unfold b
  push_cast
  rw [show -t*((n:ℝ)+1) = -t*n - t by ring,Real.exp_sub]
  field_simp
  ring

theorem grid_reach (P : Plan N) (l : ℕ) :
    Summable fun z : Fin 3 → ℤ => Abstract.reach P.L ‖gridPoint z‖ l := by
  let t := Real.log 2 / ((P.L:ℝ)^l * (8 * P.L))
  have hp := zero_lt_one.trans P.L1
  have hl := Real.log_pos (one_lt_two : (1:ℝ)<2)
  have ht : 0 < t := by unfold t; positivity
  refine (grid_exp ht).congr fun z => ?_
  rw [Abstract.reach,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold t
  congr 1
  ring

end Initial
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
