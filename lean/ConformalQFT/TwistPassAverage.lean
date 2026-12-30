import ConformalQFT.TwistPassLocal

/-! Push forward to the values of the observable. Portmanteau applies
there without extending the observable away from smooth fields. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5600

variable {μ : ℕ → Measure Sm} {P : Measure Sm} [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure P] {f : ℕ → Sm → ℂ} {g : Sm → ℂ} {C : ℝ}

lemma PatchWeak.comp (h : PatchWeak μ P) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    PatchWeak (fun n => μ (r n)) P := fun X => (h X).comp hr

private def imageLaw (P : Measure Sm) [IsProbabilityMeasure P] {g : Sm → ℂ}
    (h : Measurable g) : ProbabilityMeasure ℂ :=
  ⟨P.map g,Measure.isProbabilityMeasure_map h.aemeasurable⟩

private lemma image_limit (hw : PatchWeak μ P) (h : Moves f g)
    (hm : ∀ n, Measurable (f n)) (hg : Measurable g) :
    Tendsto (fun n => imageLaw (μ n) (hm n)) atTop (𝓝 (imageLaw P hg)) := by
  refine tendsto_of_forall_isOpen_le_liminf_nat' fun O ho => ?_
  simp only [imageLaw,ProbabilityMeasure.coe_mk,Measure.map_apply hg ho.measurableSet,
    Measure.map_apply (hm _) ho.measurableSet]
  exact open_lower hw h ho

private lemma mean_limit (hw : PatchWeak μ P) (h : Moves f g) (hm : ∀ n, Measurable (f n))
    (hb : ∀ᶠ n in atTop, Integrable (fun ζ => ‖f n ζ‖^2) (μ n) ∧
      (∫ ζ, ‖f n ζ‖^2 ∂μ n) ≤ C) :
    Tendsto (fun n => ∫ ζ, f n ζ ∂μ n) atTop (𝓝 (∫ ζ, g ζ ∂P)) := by
  have hg := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr h.pointwise)
  let Q := fun n => imageLaw (μ n) (hm n)
  have ht : Tendsto Q atTop (𝓝 (imageLaw P hg)) := image_limit hw h hm hg
  have hcomp : IsCompact (closure (range Q)) :=
    ht.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert ..) ht.isCompact_insert_range.isClosed)
  have htight : IsTightMeasureSet (range fun i => (Q i : Measure ℂ)) :=
    (isTightMeasureSet_of_isCompact_closure hcomp).subset (by
      rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩)
  have hsq : ∀ᶠ n in atTop, Measurable (id : ℂ → ℂ) ∧
      Integrable (fun x : ℂ => ‖id x‖ ^ 2) (Q n : Measure ℂ) ∧
      (∫ x, ‖id x‖ ^ 2 ∂(Q n : Measure ℂ)) ≤ C := by
    filter_upwards [hb] with n hn
    change Measurable _ ∧ Integrable _ ((μ n).map (f n)) ∧
      (∫ x, ‖id x‖ ^ 2 ∂(μ n).map (f n)) ≤ C
    have hs : AEStronglyMeasurable (fun x : ℂ => ‖id x‖ ^ 2) ((μ n).map (f n)) := by fun_prop
    rw [integrable_map_measure hs (hm n).aemeasurable,integral_map (hm n).aemeasurable hs]
    exact ⟨measurable_id,hn⟩
  have H := WeakAverage.integral (F := fun _ => id) htight ht continuous_id
    (fun _ => tendsto_snd) hsq
  have he (ν : Measure Sm) [IsProbabilityMeasure ν] {v : Sm → ℂ} (hv : Measurable v) :
      (∫ x : ℂ, x ∂(imageLaw ν hv : Measure ℂ)) = ∫ ζ, v ζ ∂ν :=
    integral_map hv.aemeasurable (f := id) measurable_id.aestronglyMeasurable
  simpa only [Q,id_eq,he] using H

theorem smooth_average (hw : PatchWeak μ P) (h : Moves f g)
    (hb : ∀ᶠ n in atTop, Measurable (f n) ∧ Integrable (fun ζ => ‖f n ζ‖^2) (μ n) ∧
      (∫ ζ, ‖f n ζ‖^2 ∂μ n) ≤ C) :
    Tendsto (fun n => ∫ ζ, f n ζ ∂μ n) atTop (𝓝 (∫ ζ, g ζ ∂P)) := by
  let F (n : ℕ) := if Measurable (f n) then f n else 0
  have he : ∀ᶠ n in atTop, F n = f n := hb.mono fun _ hn => if_pos hn.1
  have hm (n) : Measurable (F n) := by
    unfold F; split
    · assumption
    exact measurable_const
  have hf : Moves F g := by
    intro r hr φ ψ hφ
    exact (h r hr hφ).congr' ((hr.eventually he).mono fun _ hn => congrFun hn.symm _)
  have hsq : ∀ᶠ n in atTop, Integrable (fun ζ => ‖F n ζ‖^2) (μ n) ∧
      (∫ ζ, ‖F n ζ‖^2 ∂μ n) ≤ C := by
    filter_upwards [hb,he] with i hi hi'
    rw [hi']; exact hi.2
  exact (mean_limit hw hf hm hsq).congr' (he.mono fun n hn => by rw [hn])

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
