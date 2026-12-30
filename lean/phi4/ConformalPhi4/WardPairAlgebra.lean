import ConformalPhi4.Abstract.Contact

/-! Algebra after integrating the first shell. All linear forms on the
right act on the remaining shells. -/
namespace ConformalPhi4.Abstract
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
set_option maxHeartbeats 900000

theorem project_denominator (L Q : Module.End ℝ X) (R : X →ₗ[ℝ] ℝ)
    (U U' w w' : X) (c d : ℝ)
    (hw : w' = L w - d • U' + Q (c • U + w)) (hn : R (L U) = R U') :
    c * R (L U + Q U) + R (L w + Q w) = (c+d)*R U' + R w' := by
  simp only [hw,map_add,map_sub,map_smul,smul_eq_mul,hn]; ring

/-- The three restrictions enter after applying the free transition
to the second mark. The second equality redecomposes the same
single insertion at the next scale. -/
theorem project_pair (L Q : Module.End ℝ X) (N : X →ₗ[ℝ] Z →ₗ[ℝ] ℝ)
    (M M₀ : X →ₗ[ℝ] Y →ₗ[ℝ] X) (R : X →ₗ[ℝ] ℝ)
    (U U' w w' : X) (v : Y) (V v' : Z) (t₀ t₁ t₂ : X) (c d α S' : ℝ)
    (hw : w' = L w - d • U' + Q (c • U + w))
    (h₀ : N (L U) V + R (M₀ U v + L t₀) = N U' V + R t₁)
    (h₁ : N U' V + R t₁ = S' + α*R U')
    (h₂ : N w' V + α*R t₂ = N w' v' + α*R w') :
    c * (N (L U + Q U) V + R (M U v) + R (L t₀ + Q t₀)) +
      (N (L w + Q w) V + R (M w v)) -
      ((c+d)*S' + N w' v' + α*((c+d)*R U' + R w')) =
      R (M w v + c • (M U v - M₀ U v) + c • Q t₀ + -(d • t₁) + -(α • t₂)) := by
  rw [map_add R] at h₀
  have h₃ : N w' V = N (L w) V - d * N U' V + (c * N (Q U) V + N (Q w) V) := by
    simp only [hw,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul]
  simp only [map_add,map_sub,map_neg,map_smul,LinearMap.add_apply,smul_eq_mul]
  linear_combination c*h₀ + (c+d)*h₁ + h₂ - h₃

end
end ConformalPhi4.Abstract
