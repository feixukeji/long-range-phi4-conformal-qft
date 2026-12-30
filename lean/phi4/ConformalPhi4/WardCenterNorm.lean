import ConformalPhi4.WardCenterSpace

/-! The mixed norm on centered remainders and the ordinary N_h norm on
the physical layer. Neither space is completed. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality
variable {δ : ℝ}

lemma combined_nn (v : A.V y) : 0 ≤ A.combined v :=
  (apply_nonneg Anchored.starNorm v).trans (le_max_left _ _)

lemma combined_add (v w : A.V y) : A.combined (v+w) ≤ A.combined v + A.combined w := by
  unfold combined
  refine max_le ((map_add_le_add _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  refine (mul_le_mul_of_nonneg_left (map_add_le_add _ _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (le_max_right _ _) (le_max_right _ _)

lemma combined_smul (c : ℝ) (v : A.V y) : A.combined (c • v) = ‖c‖ * A.combined v := by
  unfold combined
  rw [map_smul_eq_mul,map_smul_eq_mul,mul_left_comm (ε^2),
    mul_max_of_nonneg _ _ (norm_nonneg _)]

lemma combined_neg (v : A.V y) : A.combined (-v) = A.combined v := by
  unfold combined; rw [map_neg_eq_map,map_neg_eq_map]

lemma combined_sub (v w : A.V y) : A.combined (v-w) ≤ A.combined v + A.combined w := by
  rw [sub_eq_add_neg,← combined_neg w]
  exact combined_add _ _

lemma combined_zero (A : D.Dynamics P ε) (y : Blk) : A.combined (0 : A.V y) = 0 := by
  simp [combined]

lemma combined_sep {v : A.V y} (hv : A.combined v = 0) : v = 0 := by
  have ht : ε^2 * Anchored.size v ≤ 0 := (le_max_right _ _).trans_eq hv
  have hs := pow_pos A.S.small.range.1 2
  exact Anchored.separates P.odd.pos _ (le_antisymm (nonpos_of_mul_nonpos_right ht hs)
    (apply_nonneg _ _))

abbrev Center (A : D.Dynamics P ε) (δ : ℝ) := ↥(A.physical Δ₀ δ)

def centerNorm (A : D.Dynamics P ε) (δ : ℝ) : AddGroupNorm (A.Center δ) where
  toFun v := A.combined v.val
  map_zero' := combined_zero A _
  neg' v := combined_neg v.val
  add_le' v w := combined_add v.val w.val
  eq_zero_of_map_eq_zero' _ h := Subtype.ext (combined_sep h)

@[instance_reducible] def centerAdd (A : D.Dynamics P ε) (δ : ℝ) :
    NormedAddCommGroup (A.Center δ) := AddGroupNorm.toNormedAddCommGroup (A.centerNorm δ)

@[instance_reducible] def centerScalar (A : D.Dynamics P ε) (δ : ℝ) :
    letI := A.centerAdd δ
    NormedSpace ℝ (A.Center δ) := by
  letI := A.centerAdd δ
  exact { toModule := inferInstanceAs (Module ℝ (A.Center δ))
          norm_smul_le := fun a v => (combined_smul a v.val).le }

lemma center_norm (v : A.Center δ) :
    letI := A.centerAdd δ
    ‖v‖ = A.combined v.val := rfl

lemma combined_move {x : Blk} (he : x = y) (v : A.V x) :
    A.combined (A.move he v) = A.combined v := (move_size he v).2.2

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
