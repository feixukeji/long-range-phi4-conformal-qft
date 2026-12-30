import ConformalPhi4.TheoremDCutoff

/-! The degenerate cutoff allowed by TheoremDWardFamily. -/

open MeasureTheory Filter ProbabilityTheory TopologicalSpace Set
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC
noncomputable section

lemma sm_singletons : MeasurableSingletonClass Sm := by
  constructor
  intro φ
  have he : ({φ} : Set Sm) =
      ⋂ n : ℕ, {ψ : Sm | (ψ : E3 → ℝ) (denseSeq E3 n) = (φ : E3 → ℝ) (denseSeq E3 n)} := by
    ext ψ
    simp only [mem_singleton_iff,mem_iInter,mem_ofPred]
    exact ⟨by rintro rfl _; rfl, fun h => Subtype.ext ((denseRange_denseSeq E3).equalizer
      (sm_cont ψ) (sm_cont φ) (funext h))⟩
  rw [he]
  exact MeasurableSet.iInter fun n => (ev_meas_at _ ) (measurableSet_singleton _)

namespace DCutoff

variable {D : DCutoff} (hD : ∀ x, D.g x = 0)
include hD

theorem zero_P (Δ s t : ℝ) (x : R3) : D.P Δ s t x = 0 := by
  simp [P,Cov141.PU,u,hD]

theorem zero_gaussian (Δ : ℝ) (L M q : ℕ) :
    D.Gaussian Δ L M q (Measure.dirac 0) := by
  let _ := sm_singletons
  refine ⟨inferInstance,⟨fun I => ⟨?_⟩⟩,fun x => ?_,fun x y => ?_,?_⟩
  · have hm : Measurable (fun ω : Sm => I.restrict (fun x => eval ω x)) :=
      measurable_pi_lambda _ fun x => ev_meas_at (WithLp.ofLp x.val)
    rw [Measure.map_dirac' hm]
    infer_instance
  · rw [integral_dirac]; rfl
  · rw [integral_dirac]
    simp only [zero_P hD,tsum_zero]
    exact zero_mul _
  · rw [ae_dirac_eq]
    exact fun _ _ => rfl

theorem zero_cut (Δ g m : ℝ) (L N k q : ℕ) :
    D.IsCut Δ g m L N k q (Measure.dirac 0) := by
  let _ := sm_singletons
  let U := fun φ => -D.V Δ g m (side L (N+k) q) φ
  have hi : Integrable (fun φ => Real.exp (U φ)) (Measure.dirac 0) := integrable_dirac (by simp)
  have hp : IsProbabilityMeasure ((Measure.dirac 0).tilted U) := isProbabilityMeasure_tilted hi
  refine ⟨Measure.dirac 0,fun _ => 0,zero_gaussian hD _ _ _ _, measurable_const,
    ?_, hi, inferInstance, ?_⟩
  · rw [ae_dirac_eq]
    intro f
    simp [eval]; rfl
  · change _ = ((Measure.dirac 0).tilted U).map (fun _ => 0)
    rw [Measure.map_const,measure_univ,one_smul]

theorem zero_limit (Δ g m : ℝ) (L : ℕ) :
    D.IsLimit Δ g m L (Measure.dirac 0) :=
  ⟨fun _ _ _ => Measure.dirac 0,fun _ _ => Measure.dirac 0,
    zero_cut hD Δ g m L,fun _ _ => ⟨inferInstance,fun _ => tendsto_const_nhds⟩,
    inferInstance,fun _ => tendsto_const_nhds⟩

end DCutoff

theorem DScale_zero (Δ : ℝ) : DScale Δ (Measure.dirac 0) := by
  intro r _ n f g _
  have hm (u : Fin n → 𝓢(R3,ℝ)) : Measurable (fun φ : Field R3 => fun i => φ (u i)) :=
    measurable_pi_lambda _ fun i => (WeakDual.eval_continuous (u i)).measurable
  rw [Measure.map_dirac' (hm f), Measure.map_dirac' (hm g)]
  rfl

theorem DExpWard_zero (Δ : ℝ) : DExpWard Δ (Measure.dirac 0) := by
  constructor
  · intro f _; exact integrable_dirac (by simp)
  · intro b f g _ _
    rw [integral_dirac]
    exact zero_mul _

theorem wardFamily_zero {D : DCutoff} (hD : ∀ x, D.g x = 0) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
        let Δ := (3 - ε) / 4
        ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Measure (Field R3)),
          0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧
          (∀ g₀ ∈ Ioo g₁ g₂, D.IsLimit Δ g₀ (μc g₀) L ν) ∧
          DScale Δ ν ∧ DExpWard Δ ν :=
  ⟨3, le_rfl, fun L _ _ => ⟨1,one_pos,fun _ _ =>
    ⟨1,2,fun _ => 0,Measure.dirac 0,one_pos,one_lt_two,inferInstance,
      fun g _ => DCutoff.zero_limit hD _ g 0 L,DScale_zero _,DExpWard_zero _⟩⟩⟩

end
end ConformalPhi4.Flow.FC
