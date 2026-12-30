import ConformalPhi4.WardTransportMain

/-! The change of the source on the real layer, with both diagonal
blocks and the canonical unit. The price depends on the source budget. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open Volume Joint Source FluctuationLaw
variable (F : Frame A g m C B) {S : SourcePlan P} (R : S.Ready D ε) (hS : S.Small ε)
  {j : E3 → ℝ} {t : ℝ} (hj : Ward1.BC j) (ht : Volume.mass j ≤ t)

def sourceBound (S : SourcePlan P) (t : ℝ) :=
  max (S.scale t) (NoiseMap.unitPrice S * Real.sqrt (sourcePrice N.K₁ t))

lemma sourceBound_pos (S : SourcePlan P) (t : ℝ) : 0 < sourceBound S t :=
  (S.scale_pos t).trans_le (le_max_left _ _)

def diagonalR (A : D.Dynamics P ε) (q : Module.End ℝ A.RealV) (v : A.RealV) :=
  A.realEven (q (A.realEven v)) +
    (q (v-A.realEven v) - A.realEven (q (v-A.realEven v)))

structure Change (F : Frame A g m C B) (k : ℕ) (j : E3 → ℝ) (b : ℝ) where
  map : Module.End ℝ A.RealV
  formula : ∀ v, (F.freeR k v + map v).val.val = toFineLayer P.L (oneMark A g m k j v.val.val)
  field : ∀ v, Anchored.size (map v).val ≤ b * mass j * Anchored.size v.val
  mix : ∀ v, A.combined (map v).val ≤ b * mass j * A.combined v.val
  field_diag : ∀ v, Anchored.size (diagonalR A map v).val ≤ b * (mass j)^2 * Anchored.size v.val
  mix_diag : ∀ v, A.combined (diagonalR A map v).val ≤ b * (mass j)^2 * A.combined v.val
  centered : A.combined (map (F.unitR k)).val ≤ b * ε * mass j

lemma even_move {x y : Blk} (he : x = y) (v : A.V x) :
    Anchored.even (A.move he v) = A.move he (Anchored.even v) := by
  subst y; rfl

include R hS hj ht in
theorem change (k : ℕ) : Nonempty (Change F k j (sourceBound S t)) := by
  let q := sourcePrice N.K₁ t
  have hn : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨h₁,h₂⟩ := source_noise A.J.M hj ht
  obtain ⟨E⟩ := R.operator F.critical (y := Δ₀) rfl h₁ k
  obtain ⟨U⟩ := R.operator F.critical (y := Δ₀) rfl h₂ k
  let M := A.move (parent_origin P)
  have hreal (v : A.RealV) : M (E.map v.val) ∈ A.realSpace Δ₀ := by
    change RealData (A.move (parent_origin P) (E.map v.val)).val
    rw [move_val]
    exact E.real R F.critical rfl h₁ _ v.property
  let T := ((M.comp E.map).comp (A.realSpace Δ₀).subtype).codRestrict _ hreal
  have he (v : A.RealV) : (T v).val = M (E.map v.val) := rfl
  have hu (v : A.RealV) : (diagonalR A T v).val = M (U.map v.val) := by
    have h := NoiseMap.diagonal R F.critical (y := Δ₀) rfl h₁ E U v.val
    rw [← h,map_add,map_sub,← even_move,← even_move]
    rfl
  have hE : S.bothPrice * (Real.sqrt q * mass j) ≤ sourceBound S t * mass j := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (le_max_left _ q) S.both_pos.le).trans (le_max_left (S.scale t) _)) hn
  have hU : S.bothPrice * (q * mass j^2) ≤ sourceBound S t * mass j^2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (le_max_right (Real.sqrt q) _) S.both_pos.le).trans (le_max_left (S.scale t) _)) (sq_nonneg _)
  have hE' (v : A.RealV) := E.bounds R F.critical rfl h₁ v.val
  have hU' (v : A.RealV) := U.bounds R F.critical rfl h₂ v.val
  refine ⟨⟨T,?_,?_,?_,?_,?_,?_⟩⟩
  · intro v
    change (F.freeR k v).val.val + (T v).val.val = _
    rw [F.free_formula,he,move_val,E.difference R F.critical rfl h₁,map_sub,add_sub_cancel]
  · intro v
    rw [he,(move_size _ _).1]
    exact (hE' v).1.trans (mul_le_mul_of_nonneg_right hE (apply_nonneg _ _))
  · intro v
    rw [he,(move_size _ _).2.2]
    exact (hE' v).2.trans (mul_le_mul_of_nonneg_right hE (combined_nn _))
  · intro v
    refine ((congrArg Anchored.size (hu v)).trans (move_size (parent_origin P) (U.map v.val)).1).trans_le ?_
    exact (hU' v).1.trans (mul_le_mul_of_nonneg_right hU (apply_nonneg _ _))
  · intro v
    refine ((congrArg A.combined (hu v)).trans (move_size (parent_origin P) (U.map v.val)).2.2).trans_le ?_
    exact (hU' v).2.trans (mul_le_mul_of_nonneg_right hU (combined_nn _))
  · rw [he,(move_size _ _).2.2]
    refine (E.centered R F.critical h₁ hS (source_centered A.J.M hj) F.units
      (F.exact_unit k)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) A.S.small.range.1.le) hn)
    change NoiseMap.unitPrice S * ε * (Real.sqrt q * mass j) = NoiseMap.unitPrice S * Real.sqrt q * ε * mass j
    ring

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
