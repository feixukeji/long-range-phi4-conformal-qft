import ConformalQFT.BridgeShiftConvolution
import ConformalQFT.TwistedSource

/-!
# Deterministic source shifts for the continuous prefixes (§4.6)

`band_compact` gives compact support in fine coordinates. In observation
coordinates `shift_limit` treats both endpoints independently: the limit
depends on the outgoing covariance, and the incoming covariance enters
the decaying error. One window contains the test and all the shifts.
-/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped SchwartzMap Real FourierTransform ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5700

theorem shift_limit {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) {L : ℕ} (hl : 1 < L)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0) (C D : Sm)
    (hc : ∀ x : R3, 1 < ‖x‖ → DCutoff.eval C x = low F (power ε) x)
    (hd : ∀ x : R3, 1 < ‖x‖ → DCutoff.eval D x = low F (power ε) x)
    (f : Test) (hf : HasCompactSupport f) :
    ∃ (H : ℕ → Sm) (V : Sm),
      (∀ n x, DCutoff.eval (H n) x = shiftBy L ε n C D f x) ∧
      (∀ x, DCutoff.eval V x = ∫ y, (uncut (power ε) u y - DCutoff.eval D y) * f (x-y)) ∧
      (∀ᶠ t : ℕ in atTop, (∀ n, Volume.Confined (Volume.window t) (H n)) ∧
        Volume.Confined (Volume.window t) V ∧
        (∀ x ∈ tsupport f, Mesh.Quotient.Located (Volume.window t) x)) ∧
      (∀ X : Finset Blk, Tendsto (fun n => restrictSmooth 6 (by decide) X (H n)) atTop
        (𝓝 (restrictSmooth 6 (by decide) X V))) ∧
      Tendsto (fun n => ∫ x, f x * DCutoff.eval (H n) x) atTop
        (𝓝 (∫ x, f x * DCutoff.eval V x)) := by
  let p (n : ℕ) := Shift.kernel ε ((L:ℝ)^n) C D
  let q := Shift.remainder ε u D
  have hi (n) : Integrable (p n) := Shift.kernel_integrable he hu hz hc hd (Shift.radius hl n)
  have hj : Integrable q := Shift.remainder_integrable he hl hu hz hd hB hF hn
  have ht := Shift.distance_limit he hl hu hz C D
  have hp (n) : ContDiff ℝ ∞ (Shift.applyKernel (p n) f) := Shift.smooth (hi n) (f.smooth ⊤) hf
  have hq : ContDiff ℝ ∞ (Shift.applyKernel q f) := Shift.smooth hj (f.smooth ⊤) hf
  let H (n) := Band.field (hp n)
  let V := Band.field hq
  refine ⟨H,V,fun n x => Shift.apply_eq L ε n C D f x,fun _ => rfl,?_,?_,?_⟩
  · obtain ⟨R,hR⟩ := hf.isCompact.isBounded.exists_norm_le
    obtain ⟨Y,hY,hy⟩ := Wrap.cover (R := R) hl
    filter_upwards [Volume.window_eventually hY.2] with t hsub
    have hcover (x : R3) (hx : ‖x‖ ≤ R+1) : Mesh.Quotient.Located (Volume.window t) x := by
      obtain ⟨b,hb,hx'⟩ := hy x hx
      exact ⟨b,hsub hb,hx'⟩
    refine ⟨fun n x hx => hcover (DCutoff.euclid x) (le_of_not_gt fun h => hx ?_),
      fun x hx => hcover (DCutoff.euclid x) (le_of_not_gt fun h => hx ?_),
      fun x hx => hcover x ((hR x hx).trans (le_add_of_nonneg_right zero_le_one))⟩
    · exact Shift.outside (p := p n) (fun _ => Shift.kernel_zero he hu hz hc hd
        (Shift.radius hl n)) (f := f) hR h
    exact Shift.outside (p := q) (fun _ => Shift.remainder_zero he hu hz hd) (f := f) hR h
  · exact Wrap.restrictions hp hq fun a =>
      Shift.derivatives hi hj ht (f.smooth ⊤) hf _ (axes a)
  exact Shift.pairing_limit (fun n => (hp n).continuous) hq.continuous
    (Shift.uniform hi hj ht f.continuous hf) f.continuous hf

end
end ConformalQFT.Lattice.Bridge
