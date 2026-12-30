import ConformalPhi4.WardNeutralPath
import ConformalPhi4.WardNeutralRate

/-! An inductive bound on the unprojected zero-source unit. The
normalizing scalar stays uniformly away from zero. -/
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
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)

lemma free_rest (k : ℕ) (v : A.RealV) {γ : ℝ}
    (hγ : γ = scalingDimension ε ∨ A.realEven v = v ∧ γ = 2 * scalingDimension ε) :
    Anchored.size (F.restR k v).val ≤ restRate P B ε γ * Anchored.size v.val := by
  rw [restR_apply]
  refine (F.critical.constant_rest (v := v.val) v.property F.ready F.small F.large
    (F.step k) F.units (F.exact_unit _) ?_).1
  exact hγ.imp_right fun h => ⟨congrArg Subtype.val h.1,h.2⟩

lemma small_unit (k : ℕ) : Anchored.size (F.unitR k).val ≤ 514 * blockCost P :=
  (F.unit_bound k).trans_eq (by unfold blockCost; ring)

include F I cuts h room in
lemma neutral_bounds (n i : ℕ)
    (hu : Anchored.size (F.neutral n i).val ≤ 1028 * blockCost P) :
    let c := F.scalarR (n+i) (F.neutral n i)
    1/2 ≤ c ∧ |c| ≤ 3/2 ∧
      Anchored.size (F.restR (n+i) (F.neutral n i)).val ≤ blockCost P / 4 := by
  intro c
  have hp := block_pos P
  have hr := (F.free_rest (n+i) (F.neutral n i) (Or.inl rfl)).trans
    ((mul_le_mul_of_nonneg_right (room.cap A) (apply_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left hu (by norm_num)))
  have he : |c-1| ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hp
    refine (F.neutral_residue I cuts h n i).trans ?_
    linarith only [hr,hp]
  have ht := abs_le.mp he
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

include F I cuts h room in
theorem neutral_size (n i : ℕ) :
    Anchored.size (F.neutral n i).val ≤ 1028 * blockCost P := by
  induction i with
  | zero =>
    rw [neutral]
    exact (F.small_unit _).trans (mul_le_mul_of_nonneg_right (by norm_num) (block_pos P).le)
  | succ i ih =>
    obtain ⟨_,hc,hr⟩ := F.neutral_bounds I cuts h room n i ih
    rw [neutral_step,F.identityR,Submodule.coe_add,Submodule.coe_smul_of_tower]
    refine (map_add_le_add _ _ _).trans ?_
    rw [map_smul_eq_mul,Real.norm_eq_abs]
    have hm := mul_le_mul hc (F.small_unit (n+i+1)) (apply_nonneg _ _) (by norm_num)
    linarith only [hm,hr,block_pos P]

include F I cuts h room in
theorem scalar_lower (n i : ℕ) : 1/2 ≤ F.scalarR (n+i) (F.neutral n i) :=
  (F.neutral_bounds I cuts h room n i (F.neutral_size I cuts h room n i)).1

def relative (n i : ℕ) : A.RealV →ₗ[ℝ] ℝ :=
  (F.scalarR (n+i) (F.neutral n i))⁻¹ • F.scalarR (n+i)

def projected (n i : ℕ) : Module.End ℝ A.RealV :=
  subtract (X := A.RealV) (F.freeR (n+i)) (F.relative n i) (F.neutral n (i+1))

lemma relative_even (n i : ℕ) (v : A.RealV) : F.relative n i (A.realEven v) = F.relative n i v := by
  simp only [relative,LinearMap.smul_apply,F.scalarR_even]

lemma projected_eq (n i : ℕ) (v : A.RealV) :
    F.projected n i v = F.freeR (n+i) v - F.relative n i v • F.neutral n (i+1) := rfl

lemma projected_even (n i : ℕ) (v : A.RealV) :
    F.projected n i (A.realEven v) = A.realEven (F.projected n i v) := by
  rw [projected_eq,projected_eq,relative_even,free_parity]
  exact (parity_adjust _ _ _ (F.neutral_even n (i+1))).symm

include I cuts h room in
lemma relative_scale (n i : ℕ) (v : A.RealV) :
    blockCost P * |F.relative n i v| ≤ 2 * scalarPrice P * Anchored.size v.val := by
  have hs := F.scalar_lower I cuts h room n i
  have hp := block_pos P
  have ht : 0 < F.scalarR (n+i) (F.neutral n i) := by linarith
  rw [relative,LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos ht,mul_left_comm]
  have h₁ : (F.scalarR (n+i) (F.neutral n i))⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ ht).mpr (by linarith)
  rw [mul_assoc (2:ℝ) (scalarPrice P)]
  exact mul_le_mul h₁ (F.scalar_scaled (n+i) v) (mul_nonneg hp.le (abs_nonneg _)) zero_le_two

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
