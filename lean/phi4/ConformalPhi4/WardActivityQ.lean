import ConformalPhi4.WardCanonicalFluct
import ConformalPhi4.BMSOrbitQ

/-! §2.2. The actual quadratic term on every finite layer has a canonical activity. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical

variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

def trField (w : TraceSpace X) (y : E3) :=
  ∑ x : X, (cb x.val).indicator (readTrace w x (zeroIndex 2)) y

lemma trField_eq (φ : Field σ hσ X) (y : E3) :
    trField (traces σ hσ X φ) y = fieldValue φ y := by
  refine sum_congr rfl fun x _ => ?_
  by_cases hy : y ∈ cb x.val
  · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy,read_traces _ _ _ (cb_sub_cube hy)]
  · rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hy]

lemma trField_smooth (X : Finset Blk) (u : E3 × E3 → E3) (hu : Continuous u) :
    SmoothBounded (volume.restrict (tX X)) (fun w : TraceSpace X => fun z => (trField w (u z) : ℂ)) := by
  have := finite_pair_volume X
  simp only [trField,Complex.ofReal_sum]
  apply SmoothBounded.sum
  intro x _
  apply SmoothBounded.linear (C := 1) zero_le_one
  · intro v
    let s := u ⁻¹' cb x.val
    have hs : MeasurableSet s := (cb_meas _).preimage hu.measurable
    have he : (fun z => (cb x.val).indicator (readTrace v x (zeroIndex 2)) (u z)) =
        s.indicator (fun z => readTrace v x (zeroIndex 2) (u z)) := by
      funext z; by_cases hz : u z ∈ cb x.val <;> simp [s,hz]
    apply Complex.continuous_ofReal.comp_aestronglyMeasurable
    rw [he]
    have hc : ContinuousOn (readTrace v x (zeroIndex 2)) (cube x.val.pos) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (v x (zeroIndex 2)).continuous.congr fun y => by simp [readTrace,y.property]
    exact ((aemeasurable_indicator_iff hs).mpr ((hc.comp hu.continuousOn (fun _ hy =>
      cb_sub_cube hy)).aestronglyMeasurable hs).aemeasurable).aestronglyMeasurable
  · intro v w
    exact Eventually.of_forall fun z => by
      by_cases hz : u z ∈ cb x.val
      · simp [hz,readTrace,cb_sub_cube hz]
      · simp [hz]
  · intro c v
    exact Eventually.of_forall fun z => by
      by_cases hz : u z ∈ cb x.val
      · simp [hz,readTrace,cb_sub_cube hz,Complex.real_smul]
      · simp [hz]
  · intro v
    refine Eventually.of_forall fun z => ?_
    by_cases hz : u z ∈ cb x.val
    · rw [Complex.norm_real,Set.indicator_of_mem hz,readTrace,dif_pos (cb_sub_cube hz),one_mul]
      exact (ContinuousMap.norm_coe_le_norm _ _).trans
        ((norm_le_pi_norm (v x) _).trans (norm_le_pi_norm v x))
    · simp [hz]

set_option maxHeartbeats 1400000 in
theorem TraceBound.localQ_regular (B : TraceBound σ hσ X) (j : ℕ) (g : ℂ) {C : E3 → ℝ}
    {w : WeightedKernels} (hw : FiniteKernel w)
    (hc : MemLp (fun z : E3 × E3 => (C (z.1-z.2) : ℂ)) ∞ (volume.restrict (tX X))) :
    Regular (localQ (hσ := hσ) (X := X) L j g C w) := by
  by_cases hX : IsPoly L j X
  swap
  · unfold localQ; simp only [if_neg hX]; exact Regular.const _
  let f := fun φ : TraceSpace X => g^2 * ∫ z in tX X,
    let u := trField φ z.1
    let v := trField φ z.2
    let y := z.1 - z.2
    let r : R3 := WithLp.toLp 2 y
    8 * w.rep 0 r * (W33 u v (C 0) (C y) : ℂ) -
      18 * w.rep 1 r * (W22 u v (C 0) (C y) : ℂ) -
      24 * w.rep 2 r * (W11 u v (C 0) (C y) : ℂ)
  have he : localQ (hσ := hσ) (X := X) L j g C w = fun x => f (traces σ hσ X x) := by
    funext x
    simp only [f,localQ,if_pos hX,trField_eq]
  rw [he]
  apply B.of_traces
  have := finite_pair_volume X
  have hu := trField_smooth X Prod.fst continuous_fst
  have hv := trField_smooth X Prod.snd continuous_snd
  have hr := SmoothBounded.const_fun (E := TraceSpace X) hc
  have hb (p : Fin 3) := SmoothBounded.const_fun (E := TraceSpace X) (hw.pair (X := X) p)
  unfold f W33 W22 W11
  push_cast
  apply contDiff_const.mul
  apply SmoothBounded.integral
  repeat' first
    | exact hu
    | exact hv
    | exact hr
    | exact hb _
    | exact SmoothBounded.const _
    | apply SmoothBounded.add
    | apply SmoothBounded.sub
    | apply SmoothBounded.mul

end
end ConformalPhi4.BMS
