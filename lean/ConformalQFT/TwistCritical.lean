import ConformalQFT.TwistCriticalUniform
import ConformalQFT.TwistObserveLimit
import ConformalQFT.MeshGibbs
import ConformalQFT.SpinUniqueness
import ConformalQFT.SpinSharp

/-!
# Criticality from the two twisted Laplace limits (§4.7)

The fixed-spacing limit supplies the stationary symmetric Gibbs state.
The joint limit applies uniformly to the dilates of each compact test.
After identifying the free state, its scaling limit gives both the
small two-point functions needed for uniqueness and the divergence
of susceptibility. Sharpness then applies at the given quartic coupling.
-/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
  SpinCompact
open scoped SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

theorem critical_of_twisted {ν : ConformalQFT.Law} [IsProbabilityMeasure ν] {ε g m : ℝ}
    (he : ε ∈ Ioc (0:ℝ) (1/5)) (hg : 0 < g)
    (hi : IsScaleInvariantField (dim ε) ν) (hn : NonGaussian ν)
    (hexp : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    {q L : ℕ} (hq : Odd q) (ho : Odd L) (hl : 1 < L)
    (hfix : ∀ (E : Finset Site) (a : E → ℝ), ∃ r : ℝ, Tendsto
      (fun n => ∫ σ, Real.exp (linear a σ) ∂signedLaw (power ε) g m (side_odd hq ho n))
      atTop (𝓝 r))
    (hjoint : ∀ (k l : ℕ → ℕ), Tendsto k atTop atTop → Tendsto l atTop atTop →
      ∀ (f : ℕ → Test) (f' : Test), Tendsto f atTop (𝓝 f') →
      ∀ A : Set R3, IsCompact A → (∀ n, tsupport (f n) ⊆ A) →
      Tendsto (fun n => ∫ σ, Real.exp (sampled (dim ε) ((L:ℝ)^(k n)) (f n) σ)
        ∂signedLaw (power ε) g m (side_odd hq ho (k n+l n)))
        atTop (𝓝 (∫ φ, Real.exp (φ f') ∂ν))) :
    Critical ε g m ν := by
  have hs := power_range he
  have hs' := power_interval he
  have hd : dim ε ∈ Ioo (0:ℝ) (3/2) :=
    ⟨lt_trans (by norm_num) (dim_range he).1,lt_trans (dim_range he).2 (by norm_num)⟩
  have hL : 1 < (L:ℝ) := by exact_mod_cast hl
  let μ (n : ℕ) := signedLaw (power ε) g m (side_odd hq ho n)
  obtain ⟨ρ,hρ,_,hstat,hrev,hb,hlocal,_⟩ :=
    gibbs_limit hs hg (side_odd hq ho) (Observe.side_top hq.pos hl) hfix
  have hfree := symmetric_free hs' hg hρ hstat hrev hb
  have hlap := infinite_laplace (μ := μ) hL hi hlocal
    (uniform_laplace (μ := μ) (L := (L:ℝ)) (Δ := dim ε) (ν := ν) hjoint)
  obtain ⟨hscale,_,hdiv,_,hsmall⟩ := hfree.scaling_consequences hs hg hd hL hi hn hexp hlap
  have huniq := unique_of_small_pairs hs' hg hfree hsmall
  obtain ⟨P,hP⟩ := plus_exists hs hg m
  have hplus : Plus (power ε) g m ρ := huniq P (hP.gibbs hs hg) ▸ hP
  have hzero := (hplus.eq_free_iff hfree hs hg).mp rfl
  obtain ⟨hint,hmean⟩ := SpinOrder.free_mean hs hg hfree
  refine ⟨fun _ hm => SpinSharp.sharp hs hg hm hzero,?_,ρ,hρ,huniq,hfree,hplus,
    free_pairs hs hg hfree,hdiv,hint,hmean,hscale⟩
  intro m' hm
  by_contra h
  obtain ⟨Q,hQ,_,hsum⟩ := SpinSharp.sharp hs hg hm h
  exact hdiv (hQ.unique hfree ▸ hsum)

end
end ConformalQFT.Lattice.Mesh.Quotient
