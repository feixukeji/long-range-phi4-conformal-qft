import ConformalQFT.TwistWrapLocal
import ConformalQFT.TwistWrapLimit

/-!
# Twisted mesh shifts for varying tests (§4.6)

`signedWrap_local` gives a uniform period threshold on a fixed support
and bounds the cost on any part of the torus. `moving_shift` constructs
the paths on one common polymer and identifies the block and variance
limits before periodization.
-/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped SchwartzMap FourierTransform Real ContDiff
noncomputable section
set_option maxHeartbeats 1700000

theorem moving_shift {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {s : ℝ} (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) {L : ℕ} (hl : 1 < L)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {f : ℕ → Test} {g : Test} (hf : Tendsto f atTop (𝓝 g))
    {D : Set R3} (hd : IsCompact D) (he : ∀ i, tsupport (f i) ⊆ D) :
    ∃ (Y : Finset Blk) (H : ℕ → Sm) (V : Sm), IsPoly L 0 Y ∧
      (∀ x ∈ D, ∃ b ∈ Y, x.ofLp ∈ Flow.FC.cube b.pos) ∧
      (∀ i, Volume.Confined Y (H i)) ∧ Volume.Confined Y V ∧
      (∀ i x, DCutoff.eval (H i) x = shift F s L (k i) (f i) x) ∧
      (∀ x, DCutoff.eval V x = ∫ y, prefixLimit F u s y * g (x-y)) ∧
      (∀ X : Finset Blk, Tendsto (fun i => restrictSmooth 6 (by decide) X (H i))
        atTop (𝓝 (restrictSmooth 6 (by decide) X V))) ∧
      Tendsto (fun i => quadraticShift F s L (k i) (f i)) atTop
        (𝓝 (∫ x, g x * DCutoff.eval V x)) := by
  have hg : HasCompactSupport g := hd.of_isClosed_subset (isClosed_tsupport _)
    (Wrap.support_limit hf hd he)
  obtain ⟨R,hR⟩ := hd.isBounded.exists_norm_le
  obtain ⟨Y,hY,hcover⟩ := Wrap.cover (R := R) hl
  have hp (i : ℕ) : ContDiff ℝ ∞ (shift F s L (k i) (f i)) :=
    Wrap.smooth hB hF hn hs hl _ ((f i).smooth ⊤)
  have hq := Wrap.limit_smooth hB hF hn hu hz hs hl hg
  let H (i : ℕ) := Band.field (hp i)
  let V := Band.field hq
  have hconf (i : ℕ) : Volume.Confined Y (H i) := by
    intro x hx
    refine hcover (DCutoff.euclid x) (le_of_not_gt fun h => hx ?_)
    exact Wrap.outside hB hF hn hs hl (k i) (p := f i)
      (fun y hy => hR y (he i hy)) h
  have hlim : Volume.Confined Y V := by
    intro x hx
    by_contra hout
    have hz' (i : ℕ) : (H i:E3 → ℝ) x = 0 :=
      by_contra fun h => hout (hconf i x h)
    have ht := (Wrap.values hB hF hn hu hz hs hl hk hf hg).tendsto_at (DCutoff.euclid x)
    exact hx (tendsto_nhds_unique ht (tendsto_const_nhds.congr fun i => (hz' i).symm))
  refine ⟨Y,H,V,hY,fun x hx => hcover x ((hR x hx).trans (le_add_of_nonneg_right zero_le_one)),
    hconf,hlim,fun _ _ => rfl,fun _ => rfl,?_,Wrap.variance hB hF hn hu hz hs hl hk hf hd he⟩
  exact Wrap.restrictions hp hq fun a =>
    Wrap.derivatives hB hF hn hu hz hs hl hk hf hg _ (axes a) (axes_norm a)

end
end ConformalQFT.Lattice.Mesh
