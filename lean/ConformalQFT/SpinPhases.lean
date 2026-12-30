import ConformalQFT.SpinAverages
import ConformalQFT.SpinOrder
import ConformalQFT.LatticeReflection

/-! Mass monotonicity of the two phase criteria, and the consequences of
the all-scale limit for the free state. -/
open MeasureTheory Filter Topology Set
namespace ConformalQFT.Lattice
open ConformalPhi4
variable {s g m m' : ℝ} {π π' : State}

theorem StateLimit.unique {ι : Type} {l : Filter ι} [l.NeBot] {μ : ι → State}
    (h : StateLimit μ l π) (h' : StateLimit μ l π') : π = π' := by
  have := h.1
  have := h'.1
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f =>
    tendsto_nhds_unique (h.2 f) (h'.2 f)

theorem Free.unique (h : Free s g m π) (h' : Free s g m π') : π = π' :=
  StateLimit.unique h h'

theorem Plus.unique (h : Plus s g m π) (h' : Plus s g m π') : π = π' := by
  obtain ⟨u,hu,hπ⟩ := h
  obtain ⟨v,hv,hπ'⟩ := h'
  refine hπ.unique ⟨hπ'.1,fun f => (hπ'.2 f).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [(hu a ha).unique (hv a ha)]

theorem FiniteSusceptibility.mono (h : FiniteSusceptibility s g m)
    (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hm : m ≤ m') : FiniteSusceptibility s g m' := by
  obtain ⟨P,hP,_,hχ⟩ := h
  obtain ⟨Q,hQ⟩ := free_exists hs hg m'
  have hp := free_pairs hs hg hQ
  exact ⟨Q,hQ,hp,Summable.of_nonneg_of_le (fun z => (hp z).2)
    (free_monotone hs hg hm hP hQ) hχ⟩

theorem Magnetized.anti (h : Magnetized s g m')
    (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hm : m ≤ m') : Magnetized s g m := by
  obtain ⟨P,hP,_,hp⟩ := h
  obtain ⟨Q,hQ⟩ := plus_exists hs hg m
  exact ⟨Q,hQ,plus_moment hs hg hQ,hp.trans_le (plus_monotone hs hg hm hQ hP)⟩

lemma Plus.mean_nonneg (h : Plus s g m π) (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) :
    0 ≤ ∫ σ, σ 0 ∂π := by
  obtain ⟨P,hP⟩ := free_exists hs hg m
  obtain ⟨hi,hz⟩ := SpinOrder.free_mean hs hg hP
  exact hz.ge.trans ((SpinOrder.free_plus hs hg hP h).integral (continuous_apply 0)
    (fun _ _ h => h 0) hi (plus_moment hs hg h))

theorem Plus.eq_free_iff (h : Plus s g m π) (h' : Free s g m π')
    (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) : π = π' ↔ ¬ Magnetized s g m := by
  constructor
  · rintro rfl ⟨P,hP,_,hp⟩
    rw [hP.unique h,(SpinOrder.free_mean hs hg h').2] at hp
    exact hp.false
  intro hn
  have hz := le_antisymm (le_of_not_gt fun ht =>
    hn ⟨π,h,plus_moment hs hg h,ht⟩) (h.mean_nonneg hs hg)
  exact free_of_zero_mean hs hg h' h (plus_stationary hs hg h) (volume_stationary hs hg le_rfl h') hz

theorem Magnetized.not_unique (h : Magnetized s g m) (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) :
    ∃ P Q, Gibbs s g m P ∧ Gibbs s g m Q ∧ P ≠ Q := by
  obtain ⟨P,hP⟩ := plus_exists hs hg m
  obtain ⟨Q,hQ⟩ := free_exists hs hg m
  exact ⟨P,Q,hP.gibbs hs hg,hQ.gibbs hs hg,fun he => (hP.eq_free_iff hQ hs hg).mp he h⟩

theorem Free.scaling_consequences {ν : Law} [IsProbabilityMeasure ν] {Δ L : ℝ}
    (hf : Free s g m π) (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (hd : Δ ∈ Ioo (0:ℝ) (3/2)) (hL : 1 < L)
    (hi : IsScaleInvariantField Δ ν) (hn : NonGaussian ν)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hl : ∀ f : Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc (1:ℝ) L,
      Integrable (fun σ => Real.exp (sampled Δ (L^n*r) f σ)) π ∧
      |(∫ σ, Real.exp (sampled Δ (L^n*r) f σ) ∂π) - ∫ φ, Real.exp (φ f) ∂ν| < δ) :
    ScalingLimit Δ π ν ∧ ReflectionPositive ν ∧ ¬ Summable (pair π) ∧
      Tendsto (fun n => meanSquare π (cube n)) atTop (𝓝 0) ∧
      ∀ D : Finset Site, ∀ c > (0:ℝ), ∃ z ∉ D, pair π z < c := by
  have := hf.1
  obtain ⟨h₂,hc⟩ := tests_of_laplace hL he hl
  have ht := volume_stationary hs hg le_rfl hf
  have hp := free_pairs hs hg hf
  have hw := scaling_of_tests (hf.gibbs hs hg).2.1 ht hp h₂ hc
  have hm := meanSquare_zero ht hp hd.1 h₂
  exact ⟨hw,hf.reflection hs hg hw hi,infinite_susceptibility hd.2 ht hp hw hn,hm,
    fun D _ hc => arbitrarily_small_pairs hp hm D hc⟩

end ConformalQFT.Lattice
