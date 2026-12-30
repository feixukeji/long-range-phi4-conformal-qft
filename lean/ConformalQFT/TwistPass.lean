import ConformalQFT.TwistPassRun
import ConformalQFT.TwistPassCounter

/-! The fixed-step limit of the scalar projection. The induction in
`run_limit` also keeps the joint limit of the mark at every smooth
background, in the topology of all finite block restrictions. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance Shell.fluctuation meshPotential
  BMS.potential BMS.finiteStep corner

theorem pass {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) {L : ℕ} (ho : Odd L) (hl : 43 ≤ L)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    {w : WeightedKernels} (hw : RepresentsKernel F (power ε) u w)
    {P : Measure Sm} [IsProbabilityMeasure P]
    (hP : Shell.Gaussian (Shell.limitKernel F (power ε) (Ioc 1 L)) P)
    (hk : κ ∈ Ioc 0 ((patch_cost hs hr hB hF hn).choose/64))
    (hk' : κ ∈ Ioc 0 (probe_limit hs hr hB hF hn).choose)
    {N g m : ℝ} {v : Bulk} (hp : 0 < v.g.re)
    {k : ℕ → ℕ} (ht : Tendsto k atTop atTop) {D : Finset Blk} (hd : IsPoly L 0 D)
    {f : ℕ → Test} {f' : Test} (hf : Tendsto f atTop (𝓝 f'))
    {A : Set R3} (hA : IsCompact A) (hA' : ∀ n, tsupport (f n) ⊆ A) (hD : ∀ x ∈ A, Located D x)
    {H : ℕ → Sm} {H' : Sm}
    (hH : ∀ X : Finset Blk, Tendsto (fun n => restrictSmooth 6 (by decide) X (H n)) atTop
      (𝓝 (restrictSmooth 6 (by decide) X H'))) :
    let S := actual hs hn ho he κ c
    let R := fun n => meshRun S g m (k n) D (pairing (L^(k n)) (f n)) (H n)
    let R' := continuousRun L ε (continuumCov F (power ε)) P (v.input w) D f' H'
    1 ≤ (S.late 0).h → S.CriticalOrbit N g m → v.InRange (S.late 0) →
    Approaches atTop (S.run g m) v →
    (∀ i (X : Finset Blk), (∀ x ∈ X, x.lev = 0) → ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      (∀ (β : Type) [MeasurableSpace β] (y : β → Sm), Volume.OnBlocks X y →
        Measurable fun t => (R n i).2 X (y t)) ∧
      ∀ φ, ‖(R n i).2 X φ‖ ≤ C * largeReg (2*κ) (restrictSmooth 6 (by decide) X φ)) →
    ∀ i, Tendsto (fun n => (R n i).1) atTop (𝓝 (R' i).1) := by
  intro S R R' hh hcrit hbox hlim hg i
  have hL : 1 < (L:ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hκ := hk.1
  let α := fluctuationStrength L ε κ
  have ha : 0 < α := by
    have hL' := zero_lt_one.trans hL
    unfold α fluctuationStrength
    positivity
  let U := fun n i => layer S g m (k n + i)
  let V := continuousLayer L ε (continuumCov F (power ε)) P (v.input w)
  let _ : ∀ n i, IsProbabilityMeasure (U n i).P := fun n i =>
    inferInstanceAs (IsProbabilityMeasure (noise hs hn (power_interval he) hL.le (k n+i)))
  let _ : IsProbabilityMeasure V.P := inferInstanceAs (IsProbabilityMeasure P)
  have htop (i : ℕ) : Tendsto (fun n => k n+i) atTop atTop := (tendsto_add_atTop_nat i).comp ht
  have hweak (i) : PatchWeak (fun n => (U n i).P) V.P :=
    fun X => (patch_identify hs hr hB hF hn (power_interval he) hL hP X).comp (htop i)
  have hm (i) : Moments κ α (fun n => (U n i).P) :=
    mesh_moments hs hr hB hF hn he hL hk (fun n => k n+i)
  have hfac (i) : Factors κ α (fun n => U n i) V :=
    mesh_factors hs hB hF hn he ho hL hu hz hw P hκ hp (htop i) hcrit hbox hlim
  have hct (i) : Counters L (fun n => U n i) V :=
    mesh_counters hs hr hB hF hn he ho hL hP hk' (htop i) hh hcrit hbox hlim
  -- The support guard in `initial` and `applyMark` suffices for the
  -- induction; the prescribed region is a nonempty level-zero polymer.
  have _ : D.Nonempty := hd.1.1
  have hj := pairing_moves (mesh_depth hL ht) hf hA hA'
  obtain ⟨M,hb⟩ := pairing_atoms (mesh_depth hL ht) hf hA hA' (fun _ => ho.pow.pos) hD
  exact (run_limit (u := U) (v := V) ho hκ ha ε hweak hm hfac hct hj hb
    (show Loc H H' from hH) hg i).1

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
