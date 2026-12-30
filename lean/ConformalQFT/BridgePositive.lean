import ConformalQFT.BridgePositiveLaw

/-!
# A positive covariance for changing the continuous decomposition (§4.6)

Choose the reference noise kernel as the three-dimensional marginal
of `B`. A common length threshold works for all the normalized
amplitudes and all exponents in the prescribed interval.
-/
namespace ConformalQFT.Lattice.Shell
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC
open scoped Real FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

theorem bridge_positive {B : 𝓢(R4,ℝ)} {F : 𝓢(ℝ,ℝ)}
    (hpos : ∀ x, 0 ≤ B x)
    (hrad : ∀ A : R4 ≃ₗᵢ[ℝ] R4, ∀ x, B (A x) = B x)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (h₀ : 0 < F 0) (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    ∃ (D : DCutoff) (t : ℝ → ℝ), UV.Shape D t ∧
    ∀ᶠ L : ℕ in atTop, ∀ ε ∈ Ioc (0:ℝ) (1/5), ∀ ht : 0 < t ε,
    let D' := UV.bump D (t ε) ht
    let s := power ε
    let Γ := fun x : R3 => Mesh.low F s x -
      (L:ℝ)^(-(2*dim ε)) * D'.P (dim ε) 0 1 ((L:ℝ)⁻¹ • x)
    ∃ P : Measure Sm, Gaussian Γ P := by
  obtain ⟨D,t,G,hshape,hg,hG⟩ := Bridge.reference_shape hpos hrad hB hF h₀
  refine ⟨D,t,hshape,?_⟩
  obtain ⟨lo,hlo,hi,hamp⟩ := hshape.amplitude
  filter_upwards [Bridge.tail_order h₀ hn hlo hi,eventually_ge_atTop 1] with L htail hL
  intro ε he ht D' s Γ
  have hs : s ∈ Icc (3/4:ℝ) (4/5) := by
    unfold s power
    constructor <;> linarith [he.1,he.2]
  have hd : 2*dim ε = 3-2*s := by unfold dim s power; ring
  obtain ⟨ha,_,hnorm⟩ := hamp ε he
  have hu : UV.Normalized (UV.bump D (t ε) ht) ((3-2*s)/2) := by
    rw [← hd,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hnorm
  obtain ⟨hm,v,hv,hft⟩ := Bridge.reference hg hG (by linarith [hs.1] : 0 < s) ht hu
  have h := Bridge.law hs (by exact_mod_cast hL : 1 ≤ (L:ℝ)) hft (htail s hs _ ha hm)
  have eq : (v : R3 → ℝ) = D'.u := funext hv
  unfold Γ DCutoff.P
  rw [hd,← eq]
  exact h

end
end ConformalQFT.Lattice.Shell
