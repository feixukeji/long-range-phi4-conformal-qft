import ConformalQFT.TwistObserveFixed
import ConformalQFT.TwistObserveMoving
import ConformalQFT.TwistedLimitLayer

/-!
# Laplace limits from the marked comparison (§4.6)

`fixed_limit` uses a single ordinary lattice recursion for all volumes.
`varying_limit` uses the finite-step convergence supplied in its statement,
with measurability and growth supplied by `Observe.mesh_growth`. All large
windows give the same limit since they compute the same Laplace sequence.
-/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
  SpinCompact Ordinary
open scoped SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation
  Volume.lifted march meshRun continuousRun gas dressed remainderLaw signedLaw quadraticShift

theorem varying_limit {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c g m : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (hk : 0 < κ)
    {q L : ℕ} [NeZero q] (hq : Odd q) (hq' : 29 ≤ q) (ho : Odd L) (hl : 65536 ≤ L)
    (hg : 0 < g) {u : 𝓢(R3,ℝ)}
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    {P : Measure Sm} {v : Bulk} {w : WeightedKernels}
    {k l : ℕ → ℕ} (ht : Tendsto k atTop atTop) (ht' : Tendsto l atTop atTop)
    {f : ℕ → Test} {f' : Test} (hf : Tendsto f atTop (𝓝 f'))
    {A : Set R3} (hA : IsCompact A) (hA' : ∀ n, tsupport (f n) ⊆ A) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    S.Tuned g m → Comparison hs S hq g m →
    (∀ (D : Finset Blk), IsPoly L 0 D → (∀ x ∈ A, Located D x) →
      ∀ (H : ℕ → Sm) (H' : Sm),
      (∀ X : Finset Blk, Tendsto (fun n => restrictSmooth 6 (by decide) X (H n)) atTop
        (𝓝 (restrictSmooth 6 (by decide) X H'))) →
      let R := fun n => meshRun S g m (k n) D (pairing (L^(k n)) (f n)) (H n)
      let R' := continuousRun L ε (continuumCov F (power ε)) P (v.input w) D f' H'
      (∀ i (X : Finset Blk), (∀ x ∈ X, x.lev = 0) → ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
        (∀ (β : Type) [MeasurableSpace β] (y : β → Sm), Volume.OnBlocks X y →
          Measurable fun t => (R n i).2 X (y t)) ∧
        ∀ φ, ‖(R n i).2 X φ‖ ≤ C * largeReg (2*κ) (restrictSmooth 6 (by decide) X φ)) →
      ∀ i, Tendsto (fun n => (R n i).1) atTop (𝓝 (R' i).1)) →
    ∃ V : Sm, (∀ x, DCutoff.eval V x = ∫ y, prefixLimit F u (power ε) y * f' (x-y)) ∧
    ∃ r : ℝ, Tendsto (fun n => ∫ σ, Real.exp (sampled (dim ε) ((L:ℝ)^(k n)) (f n) σ)
      ∂signedLaw (power ε) g m (side_odd hq ho (k n+l n))) atTop (𝓝 r) ∧
    ∀ᶠ t : ℕ in atTop, Tendsto (fun i => (Real.exp ((∫ x, f' x * DCutoff.eval V x)/2) : ℂ) *
      (continuousRun L ε (continuumCov F (power ε)) P (v.input w) (Volume.window t) f' V i).1)
        atTop (𝓝 (r:ℂ)) := by
  intro S inst h hcmp hpass
  have hL : 1 < L := by omega
  obtain ⟨Y,H,V,hY,hcover,hH,_,hshift,hV,hrestr,hvar⟩ :=
    moving_shift hB hF hn hu hz (power_interval he) hL ht hf hA hA'
  refine ⟨V,hV,?_⟩
  let Z (n : ℕ) := Observe.laplace hq ho ε g m (k n) (l n) (f n)
  let J (n : ℕ) := pairing (L^(k n)) (f n)
  let a (n : ℕ) := Real.exp (quadraticShift F (power ε) L (k n) (f n) / 2)
  let a' := Real.exp ((∫ x, f' x * DCutoff.eval V x)/2)
  let y (D : Finset Blk) (i : ℕ) :=
    (continuousRun L ε (continuumCov F (power ε)) P (v.input w) D f' V i).1
  have ha : Tendsto a atTop (𝓝 a') := (hvar.div_const 2).rexp
  have hlim (D : Finset Blk) (hd : IsPoly L 0 D) (hsub : Y ⊆ D) :
      ∃ r : ℝ, Tendsto Z atTop (𝓝 r) ∧
        Tendsto (fun i => (a':ℂ) * y D i) atTop (𝓝 (r:ℂ)) := by
    have hD (x) (hx : x ∈ A) : Located D x := by
      obtain ⟨b,hb,hy⟩ := hcover x hx
      exact ⟨b,hsub hb,hy⟩
    have hH' (n) : Volume.Confined D (H n) := by
      intro x hx
      obtain ⟨b,hb,hy⟩ := hH n x hx
      exact ⟨b,hsub hb,hy⟩
    obtain ⟨M,hM,hj⟩ := Observe.atomic_bound hL ht hf hA hA' hD
    obtain ⟨C,hC,hr⟩ := Observe.translation_bound hk (hrestr D)
    have hy : ∀ i, Tendsto (fun n => (meshRun S g m (k n) D (J n) (H n) i).1)
        atTop (𝓝 (y D i)) := by
      refine hpass D hd hD H V hrestr ?_
      intro i X hx
      obtain ⟨b,hb,hb'⟩ := Observe.mesh_growth hs hB hF hn he hq ho (by omega)
        hd hM hC i h hcmp
      refine ⟨b,hb,?_⟩
      filter_upwards [hj,hr] with n hj' hr'
      obtain ⟨hread,hbound⟩ := hb' (k n) hj' (H n) (hH' n) hr'
      exact ⟨fun β _ u => hread β u X hx,hbound X hx⟩
    have hread := Observe.moving_readout hs hc hB hF hn he hq hq' ho hL hg
      ht ht' hA hA' hd.2 hH' hshift hcmp
    obtain ⟨r,hr',hy'⟩ := Observe.compare_limit hs hB hF hn he hq ho (by omega) hd hM hC
      (k := k) ht' hj hH' hr (z := fun n => Z n / a n) (y := y D) h hcmp hread hy
    refine ⟨a'*r,(ha.mul hr').congr fun n => ?_,?_⟩
    · exact mul_div_cancel₀ _ (Real.exp_pos _).ne'
    rw [Complex.ofReal_mul]
    exact hy'.const_mul _
  obtain ⟨r,hr,_⟩ := hlim Y hY (Finset.Subset.refl _)
  refine ⟨r,hr,?_⟩
  filter_upwards [Volume.window_eventually hY.2] with t ht
  obtain ⟨s,hs',hs''⟩ := hlim (Volume.window t) (Limit.blocks_poly ho.pos t) ht
  exact tendsto_nhds_unique hs' hr ▸ hs''

end
end ConformalQFT.Lattice.Mesh.Quotient
