import ConformalQFT.TwistObserveGrowth

/-! Consequences of `Comparison` on the ordinary lattice. The bound
on the mark is independent of the test field and the block set. For
the scalar, the comparison is used with `l n - i` steps remaining. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Observe
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving Ordinary
open scoped SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation
  Volume.lifted march meshRun gas dressed remainderLaw

abbrev Readout {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (S : System) [NeZero S.L] {q : ℕ} [NeZero q] (hq : Odd q) (g m : ℝ)
    (k : ℕ) (j : Sm → ℝ) {D : Finset Blk} {H : Sm} (hH : Volume.Confined D H)
    (n : ℕ) (z : ℝ) :=
  let ha := side_odd hq S.odd n
  reads (remainderLaw hs S hq k n) (gas hs S g m k ha)
    (dressed hs S g m k ha j (wrapped hH (side q S.L n))) z

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c g m : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5))
    {q L : ℕ} [NeZero q] (hq : Odd q) (ho : Odd L) (hl : 43 ≤ L)
    {D : Finset Blk} {M C : ℝ}

include hB hF hl in
theorem mesh_growth (hd : IsPoly L 0 D) (hM : 0 ≤ M) (hC : 0 < C) (i : ℕ) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    S.Tuned g m → Comparison hs S hq g m →
    ∃ b ≥ (0:ℝ), ∀ (k : ℕ) {j : Sm → ℝ}, Atomic D j M → ∀ H : Sm, Volume.Confined D H →
      largeReg (2*κ) (restrictSmooth 6 (by decide) D H) ≤ C →
      let W := (meshRun S g m k D j H i).2
      Reads W ∧ ∀ X : Finset Blk, Volume.Level X → ∀ φ,
        ‖W X φ‖ ≤ b * largeReg (2*κ) (restrictSmooth 6 (by decide) X φ) := by
  intro S inst ht hcmp
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  obtain ⟨_,_,h⟩ := hcmp.2 D hd M hM C hC
  obtain ⟨b,hb,hb'⟩ := h i
  refine ⟨b,hb,?_⟩
  intro k j hj H hH hreg W
  have hr : Reads W := readable hs hn ho he κ c D hd i hj H g m ht k
  refine ⟨hr,fun X hx => ?_⟩
  have ha := (side_top hq.pos (by omega : 1 < L)).eventually
    ((agreement hs hB hF hn ho hl D hd i X hx).and (local_bound hx))
  obtain ⟨n,hsize,heq,hbound⟩ := (hb'.and ha).exists
  exact hbound (hsize k hj H hH hreg).1
    (heq (side_odd hq ho n) he κ c g m ht k hj H hH).2 hr

include hB hF hl in
theorem compare_limit (hd : IsPoly L 0 D) (hM : 0 ≤ M) (hC : 0 < C)
    {k l : ℕ → ℕ} (ht : Tendsto l atTop atTop) {j : ℕ → Sm → ℝ}
    (hj : ∀ᶠ n in atTop, Atomic D (j n) M)
    {H : ℕ → Sm} (hH : ∀ n, Volume.Confined D (H n))
    (hr : ∀ᶠ n in atTop, largeReg (2*κ) (restrictSmooth 6 (by decide) D (H n)) ≤ C)
    {z : ℕ → ℝ} {y : ℕ → ℂ} :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    S.Tuned g m → Comparison hs S hq g m →
    (∀ᶠ n in atTop, Readout hs S hq g m (k n) (j n) (hH n) (l n) (z n)) →
    (∀ i, Tendsto (fun n => (meshRun S g m (k n) D (j n) (H n) i).1) atTop (𝓝 (y i))) →
    ∃ r : ℝ, Tendsto z atTop (𝓝 r) ∧ Tendsto y atTop (𝓝 (r:ℂ)) := by
  intro S inst h hcmp hz hy
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  obtain ⟨E,hE,hstep⟩ := hcmp.2 D hd M hM C hC
  refine scalar_limit hE (x := fun n i => (meshRun S g m (k n) D (j n) (H n) i).1) ?_ hy
  intro i
  obtain ⟨_,_,hw⟩ := hstep i
  have ha := (side_top hq.pos (by omega : 1 < L)).eventually
    (agreement hs hB hF hn ho hl D hd i D hd.2)
  filter_upwards [hj,hr,hz,ht.eventually (eventually_ge_atTop i),
    (remaining ht i).eventually (hw.and ha)] with n hj' hr' hz' hi hn'
  have hz'' : Readout hs S hq g m (k n) (j n) (hH n) (i+(l n-i)) (z n) := by
    rwa [Nat.add_sub_of_le hi]
  have hh := (hn'.1 (k n) hj' (H n) (hH n) hr').2 _ hz''
  have heq := (hn'.2 (side_odd hq ho (l n-i)) he κ c g m h (k n) hj' (H n) (hH n)).1
  exact heq ▸ hh

end
end ConformalQFT.Lattice.Mesh.Quotient.Observe
