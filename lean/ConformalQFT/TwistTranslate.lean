import ConformalQFT.TwistTranslateGaussian
import ConformalQFT.TwistTranslateColumns

/-! The mesh source of §4.6. The first `k` independent integrations
translate the sampled background by the covariance applied to the source.
Only the values of `ψ` on the fundamental box are prescribed. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC
open ConformalPhi4.BMS (scalingDimension)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1500000

/-- Exact source insertion for a twisted Gaussian prefix. The change of
measure is valid for any measurable real test, including when the two
Bochner integrals vanish by the nonintegrability convention. -/
theorem translate_prefix {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) {a L : ℕ}
    (ha : Odd a) (ho : Odd L) (hl : 1 < L) (hb : 29 ≤ a) (k : ℕ) (hk : k ≠ 0)
    (f : R3 → ℝ) (hf : ∀ x, (a:ℝ)/4 ≤ ‖x‖ → f x = 0) (φ ψ : Sm)
    (hp : ∀ i : Box (a*L^k), DCutoff.eval ψ (point (L^k) i.val) =
      shift F (power ε) L k f (point (L^k) i.val))
    (G : Vector (a*L^k) → ℝ) (hG : Measurable G) :
    let N := a*L^k
    let μ := fun θ => assemble F (power ε) L N k (Measure.dirac (sample N L k ε θ))
    (∫ x, Real.exp (line (L^k) (scalingDimension ε) f x) * G x ∂μ φ) =
      Real.exp (quadraticShift F (power ε) L k f / 2 + pairing (L^k) f φ) *
        ∫ x, G x ∂μ (φ+ψ) := by
  intro N μ
  have hs' := power_interval he
  have hs : power ε ∈ Ioo (3/4:ℝ) 1 := ⟨hs'.1,by linarith [hs'.2]⟩
  have hN : Odd N := ha.mul ho.pow
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl.le
  have hbox : (L:ℝ)^k ≤ N := by exact_mod_cast Nat.le_mul_of_pos_left (L^k) ha.pos
  have hm (θ : Sm) : μ θ =
      gaussian N (Prefix.kernel F (power ε) L N k) ∗ Measure.dirac (sample N L k ε θ) :=
    Prefix.assemble_eq hB hF hn hs hL hN hbox _
  have hA := Prefix.kernel_pos hB hF hn hs hL hN hbox
  have hd := Prefix.action hB hF hn hl (show 4 ≤ a by omega) hf he ψ hp
  have hq : line (L^k) (scalingDimension ε) f (sample N L k ε ψ) =
      quadraticShift F (power ε) L k f :=
    Prefix.line_values k (zero_lt_one.trans (one_lt_pow₀ hl hk)) ε hf ψ
      (fun z => shift F (power ε) L k f (point (L^k) z)) hp
  have ht := Prefix.translate hA (Prefix.weight N (L^k) (scalingDimension ε) f)
    (sample N L k ε φ) G hG
  dsimp only at hd ht
  rw [hd] at ht
  unfold N at hq ht
  simp only [Prefix.weight_inner,hq,sample_line ha ho k ε f hf φ] at ht
  rw [hm,hm,Prefix.sample_add]
  exact ht

end
end ConformalQFT.Lattice.Mesh
