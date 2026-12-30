import ConformalPhi4.WardNeutralBound

/-! The scalar complement along a transported unit is an exact
representative. Its change of coordinates fits in the margin. -/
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

lemma rest_nonneg (P : Plan N) (B ε γ : ℝ) (he : 0 ≤ ε) : 0 ≤ restRate P B ε γ := by
  have := constantRate_pos P γ
  have := scalarPrice_pos P
  have := fieldSwap_pos P
  have := unitSwap_pos P
  unfold restRate restPrice freePrice; positivity

include I cuts h room in
theorem relative_bound (n i : ℕ) (v : A.RealV) :
    |F.relative n i v| ≤ 2 * scalarPrice P * Anchored.size (A.realEven v).val := by
  rw [← F.relative_even n i v]
  exact (le_mul_of_one_le_left (abs_nonneg _) ((by norm_num : (1:ℝ) ≤ 8).trans
    (block_big P))).trans (F.relative_scale I cuts h room n i _)

include I cuts h room in
lemma adjusted_size (n i : ℕ) (v : A.RealV) :
    Anchored.size (v - F.relative n i v • F.neutral n i).val ≤
      inflation P * Anchored.size v.val := by
  rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,sub_eq_add_neg]
  refine (map_add_le_add _ _ _).trans ?_
  rw [map_neg_eq_map,map_smul_eq_mul,Real.norm_eq_abs]
  have h₁ := mul_le_mul_of_nonneg_left (F.neutral_size I cuts h room n i)
    (abs_nonneg (F.relative n i v))
  have h₂ := F.relative_scale I cuts h room n i v
  have hn := apply_nonneg Anchored.size v.val
  have hp := mul_nonneg (scalarPrice_pos P).le hn
  unfold inflation
  linarith only [h₁,h₂,hp,hn]

private lemma relative_identity {X : Type} [AddCommGroup X] [Module ℝ X]
    (T : Module.End ℝ X) (a : X →ₗ[ℝ] ℝ) (v u w : X) (h : a u ≠ 0) :
    let c := (a u)⁻¹ * a v
    T v - c • T u = T (v-c • u) - a (v-c • u) • w := by
  intro c
  have he : a (v-c • u) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul]
    unfold c; rw [mul_right_comm,inv_mul_cancel₀ h,one_mul,sub_self]
  rw [he,zero_smul,sub_zero,map_sub,map_smul]

include I cuts h room in
lemma adjusted_eq (n i : ℕ) (v : A.RealV) :
    F.projected n i v = F.restR (n+i) (v - F.relative n i v • F.neutral n i) := by
  have h₀ : F.scalarR (n+i) (F.neutral n i) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (F.scalar_lower I cuts h room n i)).ne'
  rw [projected_eq,neutral_step,rest_formula]
  exact relative_identity (X := A.RealV) (F.freeR (n+i)) (F.scalarR (n+i)) v
    (F.neutral n i) (F.unitR (n+i+1)) h₀

include I cuts h room in
theorem projected_rate (n i : ℕ) (v : A.RealV) {γ : ℝ}
    (hγ : γ = scalingDimension ε ∨ A.realEven v = v ∧ γ = 2 * scalingDimension ε) :
    Anchored.size (F.projected n i v).val ≤
      inflation P * restRate P B ε γ * Anchored.size v.val := by
  rw [F.adjusted_eq I cuts h room,mul_comm (inflation P),mul_assoc]
  refine (F.free_rest _ _ ?_).trans (mul_le_mul_of_nonneg_left
    (F.adjusted_size I cuts h room n i v) (rest_nonneg P B ε γ A.S.small.range.1.le))
  exact hγ.imp_right fun h => ⟨by rw [parity_adjust _ _ _ (F.neutral_even n i),h.1],h.2⟩

include I cuts h room in
theorem projected_bounds (n i : ℕ) (v : A.RealV) :
    let r := Abstract.rate P.L (scalingDimension ε)
    let s := Abstract.shell P.L (scalingDimension ε)
    Anchored.size (F.projected n i v).val ≤ r * Anchored.size v.val ∧
      Anchored.size (A.realEven (F.projected n i v)).val ≤ r*s*Anchored.size (A.realEven v).val := by
  intro r s
  rw [← projected_even]
  exact ⟨(F.projected_rate I cuts h room n i v (Or.inl rfl)).trans
    (mul_le_mul_of_nonneg_right room.1 (apply_nonneg _ _)),
    (F.projected_rate I cuts h room n i _ (Or.inr ⟨realEven_proj v,rfl⟩)).trans
    (mul_le_mul_of_nonneg_right room.2 (apply_nonneg _ _))⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
