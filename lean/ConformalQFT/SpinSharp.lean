import ConformalQFT.SpinPhases
import ConformalQFT.SpinHighMass
import ConformalQFT.SpinSharpLimit

/-! Sharpness on the two sides of the tuned mass (§4.7).

`SpinSharp.abf` gives the finite Ising inequality by switching in two
replicas and cutting at the component of the field vertex. Along the
curve of `SpinSharp.curve_bound`, a small magnetization at the endpoint
bounds the zero-field susceptibility at the start.

Take `n^4` signs per site, each of size `1/(b*n^3)`, with `b^4 = 12*g`.
The factor `1 + 4*(b/n)^2*R^2` on the pair interactions tends to one,
but its effect on the internal quadratic of size `(b*n)^2/2` survives.
Thus the endpoint mass is `m - 24*g*R^2`. The block limit is taken at
fixed volume and only at the endpoints. The resulting row bound is
uniform in volume, giving `SpinSharp.sharp` for every `g > 0`.
-/
namespace ConformalQFT.Lattice
open MeasureTheory Set Filter Topology

theorem mass_phases {C G : ℝ} (hC : 0 < C) (hG : 0 < G) :
    ∃ g₀ ∈ Ioc 0 G, ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ μ : ℝ → ℝ,
      (∀ g ∈ Ioo 0 G, |μ g| ≤ C*g^2 ∧ ¬ FiniteSusceptibility s g (μ g) ∧
        ¬ Magnetized s g (μ g)) →
      (∀ g ∈ Ioo 0 G, ∀ᶠ g' in 𝓝[>] g, |μ g' - μ g| ≤ |g' - g|) →
      (∀ g ∈ Ioo 0 G, ∀ᶠ g' in 𝓝[<] g, |μ g' - μ g| ≤ |g' - g|) →
      ∀ g ∈ Ioo 0 g₀, (∀ m > μ g, FiniteSusceptibility s g m) ∧
        (∀ m < μ g, Magnetized s g m) := by
  -- The fixed-g proof is independent of the size and regularity bounds on μ.
  have _ := hC
  refine ⟨G,⟨hG,le_rfl⟩,fun s hs μ ht _ _ g hg => ?_⟩
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  obtain ⟨_,hχ,hM⟩ := ht g hg
  refine ⟨fun _ hm => SpinSharp.sharp hs' hg.1 hm hM, fun m hm => ?_⟩
  by_contra h
  exact hχ (SpinSharp.sharp hs' hg.1 hm h)

end ConformalQFT.Lattice
