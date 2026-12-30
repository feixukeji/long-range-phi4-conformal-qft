/-
`𝒮'(ℝ^d)`（弱-* 拓扑）的 Borel σ 代数由求值映射 `φ ↦ φ(f)` 生成；因此有限测度由特征泛函唯一决定。
-/
import ConformalPhi4.Statement
import ConformalPhi4.SchwartzSep
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open MeasureTheory Filter Topology Set
open scoped SchwartzMap NNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

open SchwartzSep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace FieldBorel

/-- 一切求值。 -/
noncomputable def ev (φ : Field E) (f : 𝓢(E, ℝ)) : ℝ := φ f

/-- 求值生成的 σ 代数。 -/
@[instance_reducible] noncomputable def cyl (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : MeasurableSpace (Field E) := MeasurableSpace.comap ev MeasurableSpace.pi

lemma cont_ev (f : 𝓢(E, ℝ)) : Continuous fun φ : Field E => φ f := WeakBilin.eval_continuous _ f

/-- 连续泛函由某个 `P m` 控制。 -/
lemma exists_bd (φ : Field E) : ∃ m N : ℕ, ∀ f, |φ f| ≤ N * P E m f := by
  have hc : Continuous fun f : 𝓢(E, ℝ) => φ f := (φ : 𝓢(E, ℝ) →L[ℝ] ℝ).continuous
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ E ℝ)
    ((normSeminorm ℝ ℝ).comp (φ : 𝓢(E, ℝ) →L[ℝ] ℝ).toLinearMap) (continuous_norm.comp hc)
  obtain ⟨N, hN⟩ := exists_nat_ge (C : ℝ)
  set m := s.sup (fun q => max q.1 q.2) with hm
  refine ⟨m, N, fun f => ?_⟩
  have h1 : |φ f| ≤ C * (s.sup (schwartzSeminormFamily ℝ E ℝ)) f := h f
  have h2 : s.sup (schwartzSeminormFamily ℝ E ℝ) ≤ P E m := by
    refine Finset.sup_mono fun q hq => ?_
    have h3 : max q.1 q.2 ≤ m := Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have := le_max_left q.1 q.2; have := le_max_right q.1 q.2
    omega
  exact h1.trans (mul_le_mul hN (h2 f) (apply_nonneg _ _) (Nat.cast_nonneg N))

/-- `𝒮'` 的紧集 `K_{m,N}`。 -/
def KK (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m N : ℕ) : Set (Field E) := {φ | ∀ f, |φ f| ≤ N * P E m f}

lemma meas_ev (f : 𝓢(E, ℝ)) : @Measurable _ _ (cyl E) _ fun φ : Field E => φ f :=
  Measurable.comp (measurable_pi_apply f) (comap_measurable ev)

lemma KK_meas (m N : ℕ) : MeasurableSet[cyl E] (KK E m N) := by
  obtain ⟨D, hDc, hD⟩ := exists_dense (E := E)
  have h1 : KK E m N = ⋂ d ∈ D, {φ : Field E | |φ d| ≤ N * P E m d} := by
    ext φ
    simp only [KK, mem_ofPred_eq, mem_iInter]
    refine ⟨fun h d _ => h d, fun h f => ?_⟩
    obtain ⟨m', N', hφ⟩ := exists_bd φ
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨d, hd, hdε⟩ := hD (max m m') f (ε / (N + N' + 1)) (by positivity)
    have e1 := P_mono (E := E) (le_max_left m m') (f - d)
    have e2 := P_mono (E := E) (le_max_right m m') (f - d)
    have e3 : φ f = φ d + φ (f - d) := by rw [map_sub]; ring
    have e4 : P E m d ≤ P E m f + P E m (f - d) := by
      have := map_sub_le_add (P E m) f (f - d)
      rwa [sub_sub_cancel] at this
    have e5 : (N + N' + 1 : ℝ) * (ε / (N + N' + 1)) = ε := mul_div_cancel₀ _ (by positivity)
    have e6 : 0 < ε / (N + N' + 1) := by positivity
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hN' : (0 : ℝ) ≤ N' := Nat.cast_nonneg N'
    rw [e3]
    refine (abs_add_le _ _).trans ((add_le_add (h d hd) (hφ _)).trans ?_)
    have e7 := mul_le_mul_of_nonneg_left (e4.trans (add_le_add_right (e1.trans hdε) _)) hN
    have e8 := mul_le_mul_of_nonneg_left (e2.trans hdε) hN'
    nlinarith
  rw [h1]
  refine MeasurableSet.biInter hDc fun d _ => ?_
  have h2 : MeasurableSet {t : ℝ | |t| ≤ N * P E m d} := measurableSet_le measurable_norm measurable_const
  exact meas_ev d h2

/-- 在 `K_{m,N}` 上，弱-* 拓扑由可数个求值给出。 -/
lemma nhds_KK {D : Set 𝓢(E, ℝ)} (hD : ∀ (m : ℕ) (f : 𝓢(E, ℝ)) (ε : ℝ), 0 < ε → ∃ d ∈ D, P E m (f - d) ≤ ε)
    {m N : ℕ} {φ₀ : Field E} (h0 : φ₀ ∈ KK E m N) :
    comap (fun φ : Field E => fun d : D => φ d) (𝓝 fun d : D => φ₀ d) ⊓ 𝓟 (KK E m N) ≤ 𝓝 φ₀ := by
  have key : Tendsto (id : Field E → Field E)
      (comap (fun φ : Field E => fun d : D => φ d) (𝓝 fun d : D => φ₀ d) ⊓ 𝓟 (KK E m N)) (𝓝 φ₀) := by
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto _ (ContinuousLinearMap.coe_injective)).2 fun f => ?_
    change Tendsto (fun φ : Field E => φ f) _ (𝓝 (φ₀ f))
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨d, hd, hdε⟩ := hD m f (ε / (3 * (N + 1))) (by positivity)
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : ∀ᶠ φ : Field E in comap (fun φ : Field E => fun d : D => φ d) (𝓝 fun d : D => φ₀ d),
        |φ d - φ₀ d| < ε / 3 := by
      have h2 : Tendsto (fun φ : Field E => φ d) (comap (fun φ : Field E => fun d : D => φ d) (𝓝 fun d : D => φ₀ d))
          (𝓝 (φ₀ d)) := ((continuous_apply (⟨d, hd⟩ : D)).tendsto (fun d : D => φ₀ d)).comp tendsto_comap
      exact Metric.tendsto_nhds.1 h2 _ (by positivity)
    have h3 : ∀ ψ ∈ KK E m N, |ψ (f - d)| < ε / 3 := fun ψ hψ => by
      refine (hψ _).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdε hN) ?_)
      have h4 : (N : ℝ) * (ε / (3 * (N + 1))) = ε / 3 * (N / (N + 1)) := by field_simp
      rw [h4]
      exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
    filter_upwards [h1.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self (KK E m N))] with φ h5 h6
    change dist (φ f) (φ₀ f) < ε
    rw [Real.dist_eq]
    have h7 : φ f - φ₀ f = φ (f - d) + (φ d - φ₀ d) - φ₀ (f - d) := by rw [map_sub, map_sub]; ring
    rw [h7]
    refine (abs_sub _ _).trans_lt ?_
    have := abs_add_le (φ (f - d)) (φ d - φ₀ d)
    have := h3 φ h6; have := h3 φ₀ h0
    linarith
  exact key

/-- **Borel σ 代数由求值生成。** -/
theorem borel_eq : borel (Field E) = cyl E := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU => ?_) ?_
  · change IsOpen U at hU
    obtain ⟨D, hDc, hD⟩ := exists_dense (E := E)
    have : Countable D := hDc
    set j : Field E → D → ℝ := fun φ d => φ d with hj
    have hjm : @Measurable _ _ (cyl E) _ j := @measurable_pi_lambda _ _ _ (cyl E) _ _ fun d => meas_ev _
    have h1 : U = ⋃ q : ℕ × ℕ, KK E q.1 q.2 ∩ j ⁻¹' (⋃₀ {V | IsOpen V ∧ j ⁻¹' V ∩ KK E q.1 q.2 ⊆ U}) := by
      ext φ
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_sUnion, mem_ofPred_eq]
      constructor
      · intro hφ
        obtain ⟨m, N, h⟩ := exists_bd φ
        have h2 : U ∈ comap j (𝓝 (j φ)) ⊓ 𝓟 (KK E m N) := nhds_KK hD (φ₀ := φ) h (hU.mem_nhds hφ)
        obtain ⟨A, hA, B, hB, hAB⟩ := mem_inf_iff.1 h2
        obtain ⟨V, hV, hVA⟩ := mem_comap.1 hA
        obtain ⟨V', hV', hVo, hVφ⟩ := mem_nhds_iff.1 hV
        exact ⟨(m, N), h, V', ⟨hVo, fun ψ hψ => by rw [hAB]; exact ⟨hVA (hV' hψ.1), mem_principal.1 hB hψ.2⟩⟩, hVφ⟩
      · rintro ⟨q, hq, V, ⟨-, hV⟩, hφ⟩
        exact hV ⟨hφ, hq⟩
    rw [h1]
    refine MeasurableSet.iUnion fun q => (KK_meas _ _).inter (hjm ?_)
    exact (isOpen_sUnion fun V hV => hV.1).measurableSet
  · rw [cyl, MeasurableSpace.comap_le_iff_le_map]
    have h1 : Measurable (ev : Field E → 𝓢(E, ℝ) → ℝ) := measurable_pi_lambda _ fun f => (cont_ev f).measurable
    exact h1

lemma meas_J : Measurable (ev : Field E → 𝓢(E, ℝ) → ℝ) :=
  measurable_pi_lambda _ fun f => (cont_ev f).measurable

lemma ext_map {ν ν' : Measure (Field E)} (h : ν.map ev = ν'.map ev) : ν = ν' := by
  ext A hA
  have h1 : MeasurableSet[cyl E] A := borel_eq (E := E) ▸ hA
  obtain ⟨B, hB, rfl⟩ := h1
  rw [← Measure.map_apply meas_J hB, h, Measure.map_apply meas_J hB]

/-- **特征泛函唯一决定有限测度。** -/
theorem ext_charFun {ν ν' : Measure (Field E)} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : ∀ f : 𝓢(E, ℝ), ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂ν =
      ∫ φ : Field E, Complex.exp (φ f * Complex.I) ∂ν') : ν = ν' := by
  classical
  refine ext_map ?_
  refine IsProjectiveLimit.unique (P := fun I => (ν.map ev).map I.restrict) (fun I => rfl) fun I => ?_
  change (ν'.map ev).map I.restrict = (ν.map ev).map I.restrict
  have m1 : Measurable fun x : 𝓢(E, ℝ) → ℝ => I.restrict x := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  rw [Measure.map_map m1 meas_J, Measure.map_map m1 meas_J]
  refine Measure.ext_of_charFunDual ?_
  funext l
  have key : ∀ φ : Field E, l ((I.restrict ∘ ev) φ) = φ (∑ i : I, l (Pi.single i 1) • (i : 𝓢(E, ℝ))) := by
    intro φ
    have h1 : (I.restrict ∘ ev) φ = ∑ i : I, φ i • (Pi.single i (1 : ℝ) : I → ℝ) := by
      funext i
      simp only [Function.comp, Finset.restrict, ev, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have e : ∀ μ : Measure (Field E), charFunDual (μ.map (I.restrict ∘ ev)) l =
      ∫ φ : Field E, Complex.exp (φ (∑ i : I, l (Pi.single i 1) • (i : 𝓢(E, ℝ))) * Complex.I) ∂μ := by
    intro μ
    rw [charFunDual_apply, integral_map (m1.comp meas_J).aemeasurable (by fun_prop)]
    simp only [key]
  rw [e, e, h]

end FieldBorel

end ConformalPhi4
