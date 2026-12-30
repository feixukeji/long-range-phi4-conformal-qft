/-
`𝒮'(ℝ^d)`（弱-* 拓扑）上的弱收敛：紧性加特征泛函在稠密集上收敛，推出弱收敛到一个概率测度。
-/
import ConformalPhi4.FieldBorel
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory Filter Topology Set
open scoped SchwartzMap NNReal ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open SchwartzSep FieldBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace WeakConv

lemma ev_inducing : IsInducing (ev : Field E → 𝓢(E, ℝ) → ℝ) := ⟨rfl⟩

lemma P_cont (m : ℕ) : Continuous (P E m) :=
  Seminorm.continuous_finsetSup fun q _ => (schwartz_withSeminorms ℝ E ℝ).continuous_seminorm q

/-- `K_{m,N}` 是弱-* 紧的。 -/
theorem KK_compact (m N : ℕ) : IsCompact (KK E m N) := by
  rw [ev_inducing.isCompact_iff]
  have h1 : ev '' KK E m N = {g : 𝓢(E, ℝ) → ℝ | (∀ f, g f ∈ Icc (-(N * P E m f)) (N * P E m f)) ∧ (∀ f h, g (f + h) = g f + g h) ∧ ∀ (c : ℝ) f, g (c • f) = c * g f} := by
    ext g
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨fun f => abs_le.1 (hφ f), fun f h => map_add φ f h, fun c f => by show φ (c • f) = _; rw [map_smul]; rfl⟩
    · rintro ⟨h1, h2, h3⟩
      let l : 𝓢(E, ℝ) →ₗ[ℝ] ℝ := { toFun := g, map_add' := h2, map_smul' := fun c f => h3 c f }
      have hc : Continuous l := by
        refine continuous_of_continuousAt_zero l ?_
        have h4 : Tendsto (fun f : 𝓢(E, ℝ) => (N : ℝ) * P E m f) (𝓝 0) (𝓝 0) := by
          have := ((P_cont (E := E) m).const_mul (N : ℝ)).tendsto 0
          rwa [map_zero, mul_zero] at this
        rw [ContinuousAt, map_zero]
        exact squeeze_zero_norm (fun f => abs_le.2 (h1 f)) h4
      exact ⟨(⟨l, hc⟩ : 𝓢(E, ℝ) →L[ℝ] ℝ), fun f => abs_le.2 (h1 f), rfl⟩
  rw [h1]
  have h2 : IsCompact (Set.pi univ fun f : 𝓢(E, ℝ) => Icc (-(N * P E m f)) (N * P E m f)) := isCompact_univ_pi fun _ => isCompact_Icc
  refine h2.of_isClosed_subset ?_ fun g hg f _ => hg.1 f
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · have : {g : 𝓢(E, ℝ) → ℝ | ∀ f, g f ∈ Icc (-(N * P E m f)) (N * P E m f)} = Set.pi univ fun f : 𝓢(E, ℝ) => Icc (-(N * P E m f)) (N * P E m f) := by ext g; exact ⟨fun h f _ => h f, fun h f => h f (mem_univ f)⟩
    show IsClosed {g : 𝓢(E, ℝ) → ℝ | ∀ f, g f ∈ Icc (-(N * P E m f)) (N * P E m f)}
    rw [this]; exact h2.isClosed
  · have : {g : 𝓢(E, ℝ) → ℝ | ∀ f h, g (f + h) = g f + g h} = ⋂ f, ⋂ h, {g | g (f + h) = g f + g h} := by ext g; simp
    show IsClosed {g : 𝓢(E, ℝ) → ℝ | ∀ f h, g (f + h) = g f + g h}
    rw [this]
    exact isClosed_iInter fun f => isClosed_iInter fun h => isClosed_eq (continuous_apply (f + h)) ((continuous_apply f).add (continuous_apply h))
  · have : {g : 𝓢(E, ℝ) → ℝ | ∀ (c : ℝ) f, g (c • f) = c * g f} = ⋂ c : ℝ, ⋂ f, {g | g (c • f) = c * g f} := by ext g; simp
    show IsClosed {g : 𝓢(E, ℝ) → ℝ | ∀ (c : ℝ) f, g (c • f) = c * g f}
    rw [this]
    exact isClosed_iInter fun c => isClosed_iInter fun f => isClosed_eq (continuous_apply (c • f)) (continuous_const.mul (continuous_apply f))

instance : T2Space (Field E) := T2Space.of_injective_continuous (f := (ev : Field E → 𝓢(E, ℝ) → ℝ))
  (fun φ ψ h => ContinuousLinearMap.ext fun f => congrFun h f) ev_inducing.continuous

lemma cexp_cont (f : 𝓢(E, ℝ)) : Continuous fun φ : Field E => Complex.exp (φ f * Complex.I) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (cont_ev f)).mul continuous_const)

lemma cexp_norm (f : 𝓢(E, ℝ)) (φ : Field E) : ‖Complex.exp (φ f * Complex.I)‖ ≤ 1 := by
  rw [Complex.norm_exp_ofReal_mul_I]

/-- 特征泛函对试验函数连续。 -/
lemma char_cont (ν : Measure (Field E)) [IsFiniteMeasure ν] : Continuous fun f : 𝓢(E, ℝ) => ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂ν := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun f => (cexp_cont f).aestronglyMeasurable) (fun f => ae_of_all _ (cexp_norm f)) (integrable_const _) (ae_of_all _ fun φ => ?_)
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (φ : 𝓢(E, ℝ) →L[ℝ] ℝ).continuous).mul continuous_const)

/-- 特征泛函在稠密集上相等就够了。 -/
theorem ext_dense {ν ν' : Measure (Field E)} [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {D : Set 𝓢(E, ℝ)} (hD : Dense D)
    (h : ∀ f ∈ D, ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂ν = ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂ν') : ν = ν' :=
  ext_charFun fun f => congrFun ((char_cont ν).ext_on hD (char_cont ν') h) f

/-- 特征泛函是概率测度的连续函数。 -/
lemma char_meas_cont (f : 𝓢(E, ℝ)) : Continuous fun ν : ProbabilityMeasure (Field E) => ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂(ν : Measure (Field E)) := by
  have h1 : ∀ g : Field E →ᵇ ℝ, Continuous fun ν : ProbabilityMeasure (Field E) => ∫ φ, g φ ∂(ν : Measure (Field E)) := fun g => by
    rw [continuous_iff_continuousAt]
    exact fun ν => (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id) g
  let c : Field E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun φ => Real.cos (φ f)) (Real.continuous_cos.comp (cont_ev f)) 1 fun φ => Real.abs_cos_le_one _
  let s : Field E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun φ => Real.sin (φ f)) (Real.continuous_sin.comp (cont_ev f)) 1 fun φ => Real.abs_sin_le_one _
  have e : ∀ ν : ProbabilityMeasure (Field E), ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂(ν : Measure (Field E)) =
      ((∫ φ, c φ ∂(ν : Measure (Field E)) : ℝ) : ℂ) + ((∫ φ, s φ ∂(ν : Measure (Field E)) : ℝ) : ℂ) * Complex.I := fun ν => by
    have i1 : Integrable (fun φ => c φ) (ν : Measure (Field E)) := c.integrable _
    have i2 : Integrable (fun φ => s φ) (ν : Measure (Field E)) := s.integrable _
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add i1.ofReal (i2.ofReal.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    show Complex.exp (φ f * Complex.I) = ((Real.cos (φ f) : ℝ) : ℂ) + ((Real.sin (φ f) : ℝ) : ℂ) * Complex.I
    rw [Complex.exp_mul_I]; push_cast; rfl
  simp only [e]
  exact (Complex.continuous_ofReal.comp (h1 c)).add ((Complex.continuous_ofReal.comp (h1 s)).mul continuous_const)

/-- **弱收敛的判据。** 一列概率测度对 `K_{m,N}` 一致紧，特征泛函在稠密集上收敛，则弱收敛到一个概率测度。 -/
theorem weak_of_char {ν : ℕ → Measure (Field E)} [∀ n, IsProbabilityMeasure (ν n)]
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ m N : ℕ, ∀ n, ν n (KK E m N)ᶜ ≤ ε) {D : Set 𝓢(E, ℝ)} (hD : Dense D) {c : 𝓢(E, ℝ) → ℂ}
    (h : ∀ f ∈ D, Tendsto (fun n => ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂(ν n)) atTop (𝓝 (c f))) :
    ∃ ν₀ : Measure (Field E), IsProbabilityMeasure ν₀ ∧ WeakLim ν atTop ν₀ ∧ ∀ f ∈ D, ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂ν₀ = c f := by
  set μ : ℕ → ProbabilityMeasure (Field E) := fun n => ⟨ν n, inferInstance⟩ with hμ
  have hc : IsCompact (closure (range μ)) := by
    refine isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_)
    obtain ⟨m, N, h1⟩ := ht ε hε
    refine ⟨KK E m N, KK_compact m N, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact h1 n
  have hmem : ∀ᶠ n in atTop, μ n ∈ closure (range μ) := Eventually.of_forall fun n => subset_closure (mem_range_self n)
  have hcl : ∀ ν₀ : ProbabilityMeasure (Field E), MapClusterPt ν₀ atTop μ → ∀ f ∈ D, ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂(ν₀ : Measure (Field E)) = c f := fun ν₀ hν f hf => by
    have h1 := MapClusterPt.continuousAt_comp (f := fun ν : ProbabilityMeasure (Field E) => ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂(ν : Measure (Field E))) (char_meas_cont f).continuousAt hν
    have h2 : Tendsto ((fun ν : ProbabilityMeasure (Field E) => ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂(ν : Measure (Field E))) ∘ μ) atTop (𝓝 (c f)) := h f hf
    have h3 : ClusterPt _ (𝓝 (c f)) := ClusterPt.mono h1 h2
    exact @eq_of_nhds_neBot _ _ _ _ _ h3
  obtain ⟨ν₀, -, h0⟩ := hc.exists_mapClusterPt_of_frequently hmem.frequently
  have hu : ∀ ν' : ProbabilityMeasure (Field E), MapClusterPt ν' atTop μ → ν' = ν₀ := fun ν' h' => by
    haveI : IsProbabilityMeasure (ν' : Measure (Field E)) := ν'.2
    exact Subtype.ext (ext_dense (ν := (ν' : Measure (Field E))) (ν' := (ν₀ : Measure (Field E))) hD fun f hf => (hcl ν' h' f hf).trans (hcl ν₀ h0 f hf).symm)
  have hlim : Tendsto μ atTop (𝓝 ν₀) := hc.tendsto_nhds_of_unique_mapClusterPt hmem fun ν' _ h' => hu ν' h'
  exact ⟨ν₀, inferInstance, fun G => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim G, hcl ν₀ h0⟩

end WeakConv

end ConformalPhi4
