import ConformalQFT.MeshMixed
import ConformalQFT.MeshKernels
import ConformalQFT.MeshSchurIntegral

/-! Pointwise, finite-range and Schur bounds for the interpolated fluctuation
covariance, including the initial layer and its diagonal term. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Shell
open scoped SchwartzMap ContDiff FourierTransform

theorem fluctuation_schur {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (m n : ℕ) (hm : m ≤ 10) (hn' : n ≤ 10) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ,
    ∀ a : Fin m → R3, ∀ b : Fin n → R3, (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
    let c := mixed m n a b (liftCov K (spacing L k) (fluctuation F s ((3-2*s)/2) L k))
    (∀ x y, |c x y| ≤ C) ∧ (∀ x y, L/32 + 40*spacing L k < ‖x-y‖ → c x y = 0) ∧
    ∀ x, Integrable (c x) ∧ (∫ y, |c x y|) ≤ C * (if 2 ≤ m+n then 1 else L^(2*s)) := by
  obtain ⟨A, ha, hA⟩ := Schur.fluctuation_decay hs hr hB hF hn m n hm hn'
  obtain ⟨M, hM, hrow⟩ := Schur.row_bound
  refine ⟨A*M, mul_pos ha (zero_lt_one.trans_le hM), ?_⟩
  intro s h L hL k a b hu hv c
  have he := hA s h L hL k a b hu hv
  have h₀ : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  have hz : ∀ x y, L/32 + 40*spacing L k < ‖x-y‖ → c x y = 0 :=
    Schur.fluctuation_range hs hB hF h₀ hL _ k a b
  refine ⟨fun x y => (he x y).trans ?_, hz, fun x => ?_⟩
  · exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_one_of_one_le_of_nonpos (Schur.reach_one _)
        (by linarith [h.2, Nat.cast_nonneg (α := ℝ) (m+n)])).trans hM) ha.le
  · refine hrow s h L hL (m+n) A ha.le x (c x) (mixed_continuous_right hs _ _ a b x)
      (he x) fun y hy => hz x y ?_
    have hd : spacing L k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
    linarith

end ConformalQFT.Lattice.Mesh
