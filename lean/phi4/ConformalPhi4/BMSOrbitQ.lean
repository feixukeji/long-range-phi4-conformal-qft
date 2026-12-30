import ConformalPhi4.BMSOrbitKernels

/-! 固定有限层上 Q 的正则性。计算奇异核的统一界仍使用 B5。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
noncomputable section

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

theorem finite_pair_volume (X : Finset Blk) :
    IsFiniteMeasure ((volume : Measure (E3 × E3)).restrict (tX X)) := by
  have hs : tX X ⊆ (cbU X) ×ˢ (cbU X) := by
    rintro z ⟨a,ha,b,hb,h₁,h₂,_⟩
    exact ⟨Set.mem_biUnion ha h₁, Set.mem_biUnion hb h₂⟩
  have hn : (volume : Measure E3) (cbU X) ≠ ⊤ := ((cbU_vol X).trans_lt (by simp)).ne
  constructor
  rw [Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono hs) ?_
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hn hn)

theorem TraceBound.pair_value (H : TraceBound σ hσ X) (p : E3 × E3 → E3) (hp : Continuous p) :
    SmoothBounded (volume.restrict (tX X)) (fun φ : Field σ hσ X => fun z =>
      (fieldValue φ (p z) : ℂ)) := by
  have := finite_pair_volume X
  obtain ⟨C,hC,h⟩ := H
  simp only [fieldValue, Complex.ofReal_sum]
  apply SmoothBounded.sum
  intro x _
  let s := p ⁻¹' cb x.val
  have hs : MeasurableSet s := (cb_meas x.val).preimage hp.measurable
  apply SmoothBounded.linear hC
  · intro φ
    have he : (fun z => (cb x.val).indicator (fieldTrace φ x (zeroIndex 2)) (p z)) =
        s.indicator (fun z => fieldTrace φ x (zeroIndex 2) (p z)) := by
      funext z
      by_cases hz : p z ∈ cb x.val <;> simp [s,hz]
    apply Complex.continuous_ofReal.comp_aestronglyMeasurable
    rw [he]
    exact ((aemeasurable_indicator_iff hs).mpr
      ((((fieldHasTraces φ).1 x (zeroIndex 2)).1.comp hp.continuousOn
        (fun _ hy => cb_sub_cube hy)).aestronglyMeasurable hs).aemeasurable).aestronglyMeasurable
  · intro φ ψ
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases hy : p z ∈ cb x.val
    · simp only [Set.indicator_of_mem hy, Pi.add_apply, trace_sum φ ψ _ _ (cb_sub_cube hy),
        Complex.ofReal_add]
    · simp [hy]
  · intro c φ
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases hy : p z ∈ cb x.val
    · simp only [Set.indicator_of_mem hy, Pi.smul_apply, trace_scale c φ _ _ (cb_sub_cube hy),
        Complex.ofReal_mul,Complex.real_smul]
    · simp [hy]
  · intro φ
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    by_cases hy : p z ∈ cb x.val
    · rw [Set.indicator_of_mem hy]
      exact (trace_le_direction φ x _ (cb_sub_cube hy)).trans (h φ)
    · rw [Set.indicator_of_notMem hy,abs_zero]
      positivity

private theorem wick_pair_smooth {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {u v r : E → α → ℂ} (c : ℂ)
    (hu : SmoothBounded μ u) (hv : SmoothBounded μ v) (hr : SmoothBounded μ r) :
    SmoothBounded μ (fun x y =>
      u x y ^ 3 * v x y ^ 3 - 3 * c * (u x y * v x y ^ 3 + u x y ^ 3 * v x y) +
      9 * c ^ 2 * u x y * v x y - 9 * r x y * u x y ^ 2 * v x y ^ 2 +
      9 * c * r x y * (u x y ^ 2 + v x y ^ 2) - 9 * c ^ 2 * r x y +
      18 * r x y ^ 2 * u x y * v x y - 6 * r x y ^ 3) ∧
    SmoothBounded μ (fun x y => (u x y ^ 2 - v x y ^ 2) ^ 2 - 4 * c * (u x y - v x y) ^ 2 -
      8 * (c - r x y) * u x y * v x y + 4 * (c - r x y) * (c + r x y)) ∧
    SmoothBounded μ (fun x y => (u x y - v x y) ^ 2 - 2 * c + 2 * r x y) := by
  refine ⟨?_,?_,?_⟩ <;>
    repeat' first
      | exact hu
      | exact hv
      | exact hr
      | exact SmoothBounded.const _
      | apply SmoothBounded.add
      | apply SmoothBounded.sub
      | apply SmoothBounded.mul

namespace Orbit
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)

theorem C_bound (i : ℕ) :
    MemLp (fun z : E3 × E3 => ((O.D i).C (z.1-z.2) : ℂ)) ∞ (volume.restrict (tX X)) := by
  have he := O.S.M.delta
  unfold scalingDimension at he
  obtain ⟨C,hC,hb⟩ := noiseCovariance_smooth O.S.D O.S.par P.odd P.L180
    (by linarith [O.S.sm.range.2]) (by linarith [O.S.sm.range.1]) i
  have hh : (O.D i).C = (C : E3 → ℝ) := (O.norm.wick i).trans hC.symm
  rw [hh]
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp ((sm_cont C).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
    (4 * (O.S.D.cS [] * O.S.D.cS [])) (Filter.Eventually.of_forall fun z => ?_)
  rw [Complex.norm_real,Real.norm_eq_abs]
  simpa only [pw_nil] using hb [] (z.1-z.2)

set_option maxHeartbeats 1200000 in
theorem Q_smooth (i : ℕ) (hX : IsPoly P.L 0 X) :
    ContDiff ℝ 9 (localQ (hσ := O.S.rg.hσ) (X := X) P.L 0 (O.x i).g (O.D i).C (O.x i).w) := by
  have := finite_pair_volume X
  have H := O.traceBound hX.2
  have hu := H.pair_value Prod.fst continuous_fst
  have hv := H.pair_value Prod.snd continuous_snd
  obtain ⟨h₁,h₂,h₃⟩ := wick_pair_smooth (O.ck i : ℂ) hu hv (SmoothBounded.const_fun (O.C_bound i))
  have hw (p : Fin 3) := SmoothBounded.const_fun (E := Field O.S.par.σ O.S.rg.hσ X)
    ((O.finiteKernel i).pair (X := X) p)
  have h := ((((SmoothBounded.const 8).mul (hw 0)).mul h₁).sub
    (((SmoothBounded.const 18).mul (hw 1)).mul h₂)).sub
    (((SmoothBounded.const 24).mul (hw 2)).mul h₃)
  unfold localQ
  simp only [if_pos hX,W33,W22,W11]
  push_cast
  exact contDiff_const.mul h.integral

end Orbit
end
end ConformalPhi4.BMS
