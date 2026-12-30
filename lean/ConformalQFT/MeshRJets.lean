import ConformalQFT.MeshEnvelope

/-! Bounds for the mesh remainder extraction before cancellation of the
mixed terms. Each fine-block average is bounded by the full parent block. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Stability QEstimate
open private point_shrink from ConformalQFT.MeshShrink

variable {σ M L n : ℕ} {hσ : 2 ≤ σ} {l : Blk} {C h B ε : ℝ}

attribute [local irreducible] rcount

theorem r_jets (hM : Odd M) (T : TraceBound σ hσ {l}) (hC : 0 ≤ C) (hS : Sob σ hσ C)
    (ho : Odd L) (he : ε ∈ Set.Ioc (0:ℝ) 1) {a : Coefficients} (hB : 0 ≤ B)
    (ha : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i, ‖a X i‖ ≤ B)
    {W : Finset Blk} (hw : W.card ≤ 8) (hh : 0 < h) (φ : BMS.Field σ hσ {l}) :
    Jets (directionNorm σ hσ {l}) φ h n (rcost n L * B * meshBudget (M*L) C h φ)
      (meshExtractR M L (scalingDimension ε) W a) := by
  let G := fun X (x : Blk) (ψ : BMS.Field σ hσ {l}) =>
    (∑ z ∈ sites M x.pos, extractionValue M L (scalingDimension ε) (a X) ψ z) / (M:ℂ)^3
  let F := fun X (ψ : BMS.Field σ hσ {l}) =>
    ∑ x ∈ X.filter (fun x => up (L := L) x = l), G X x ψ
  let b := rfactor n * B * ((L:ℝ)^3 * meshBudget (M*L) C h φ)
  have h₀ : 0 ≤ rfactor n * B := by unfold rfactor; positivity
  have hb : 0 ≤ b := by
    refine mul_nonneg h₀ (mul_nonneg (by positivity) ?_)
    unfold meshBudget
    exact add_nonneg (add_nonneg (add_nonneg zero_le_one (pow_nonneg hh.le 4))
      (mul_nonneg hC (CubeSobolev.gradient_nn φ))) (by unfold quartic; positivity)
  have hF (X) (hX : X ∈ FSp.clos L W) : Jets (directionNorm σ hσ {l}) φ h n (8*b) (F X) := by
    obtain ⟨hp,h8,_⟩ := (Finset.mem_filter.mp hX).2
    refine (sum_jets (X.filter (fun x => up (L := L) x = l)) (A := b) (F := G X) ?_).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le _ _).trans h8) hb)
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    refine (jets_average (A := rfactor n * B) M (sites M x.pos) φ
      (fun z => envelope C h φ (point (M*L) z).ofLp)
      (fun z ψ => extractionValue M L (scalingDimension ε) (a X) ψ z) ?_).mono
        (mul_le_mul_of_nonneg_left (envelope_shrink ho hM hx' hC φ) h₀)
    intro z hz
    have hy : (L:ℝ)⁻¹ • (point M z).ofLp ∈ Flow.FC.cube l.pos := by
      rw [← hx']
      exact cb_sub_cube (shrink_cb ho x ⟨_, point_in_cb hM x hz, rfl⟩)
    simp only [extractionValue, point_shrink]
    exact rpoint T hC hS ho.pos he (ha X hp h8) hy φ
  refine (sum_jets _ hF).mono ?_
  have ht : ((FSp.clos L W).card : ℝ) ≤ rcount L := by
    unfold rcount
    exact Nat.cast_le.mpr (card_clos_le (L := L) hw)
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 8*b)).trans_eq ?_
  unfold b rcost
  ring

end ConformalQFT.Lattice.Mesh
