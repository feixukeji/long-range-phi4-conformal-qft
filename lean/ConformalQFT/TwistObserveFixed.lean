import ConformalQFT.TwistObserveCompare

/-! At bare spacing the ordinary scalar at each stopping step is
independent of the volume. No limit in the mesh is involved. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
  SpinCompact Ordinary
open scoped SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation
  Volume.lifted march meshRun gas dressed remainderLaw signedLaw

private lemma wrapped_zero {D : Finset Blk} (h : Volume.Confined D 0) (a : ℕ) [NeZero a] :
    wrapped h a = 0 := by
  rw [wrapped_eq]
  apply Subtype.ext
  funext x
  rw [signedWrap_eval]
  change (∑' z : Site, (-1:ℝ)^(z 1) * 0) = 0
  simp

theorem fixed_limit {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c g m : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (hk : 0 < κ)
    {q L : ℕ} [NeZero q] (hq : Odd q) (hq' : 29 ≤ q) (ho : Odd L) (hl : 65536 ≤ L)
    (hg : 0 < g) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    S.Tuned g m → Comparison hs S hq g m → ∀ (E : Finset Site) (a : E → ℝ),
    ∃ r : ℝ, Tendsto (fun n => ∫ σ, Real.exp (linear a σ)
      ∂signedLaw (power ε) g m (side_odd hq ho n)) atTop (𝓝 r) := by
  intro S inst h hcmp E a
  have hL : 1 < L := by omega
  obtain ⟨R,hR⟩ := (E.finite_toSet.image embed).isBounded.exists_norm_le
  obtain ⟨D,hd,hD⟩ := Wrap.cover (R := R) hL
  have hj := cylinder_atomic (B := D) a fun z hz =>
    hD _ ((hR _ (mem_image_of_mem _ hz)).trans (le_add_of_nonneg_right zero_le_one))
  have hH : Volume.Confined D 0 := fun _ hn => (hn rfl).elim
  let C := max κ (largeReg (2*κ) (restrictSmooth 6 (by decide) D 0))
  have hC : 0 < C := hk.trans_le (le_max_left ..)
  let z (n : ℕ) := ∫ σ, Real.exp (linear a σ) ∂signedLaw (power ε) g m (side_odd hq ho n)
  have hz : ∀ᶠ n in atTop, Observe.Readout hs S hq g m 0 (cylinder a) hH n (z n) := by
    have ht := Observe.side_top (by omega : 0 < q) hL
    filter_upwards [eventually_gt_atTop 0,cube_exhaust ht E] with n hn' hE
    unfold Observe.Readout
    rw [wrapped_zero]
    exact fixed_observation hs hc hB hF hn (κ := κ) (c := c) he hq ho hg m n hn'.ne' a hE
  obtain ⟨r,hr,_⟩ := Observe.compare_limit hs hB hF hn he hq ho (by omega)
    hd hj.nonneg hC (k := fun _ => 0) (l := id) tendsto_id (j := fun _ => cylinder a)
    (Eventually.of_forall fun _ => hj) (H := fun _ => 0) (fun _ => hH)
    (Eventually.of_forall fun _ => le_max_right ..) (z := z)
    (y := fun i => (meshRun S g m 0 D (cylinder a) 0 i).1) h hcmp hz
    (fun _ => tendsto_const_nhds)
  exact ⟨r,hr⟩

end
end ConformalQFT.Lattice.Mesh.Quotient
