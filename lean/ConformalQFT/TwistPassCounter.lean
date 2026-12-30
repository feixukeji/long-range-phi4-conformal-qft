import ConformalQFT.TwistPassBulk
import ConformalQFT.TwistPassCorner

/-! Identification of the two continuum counterterms. The six mesh
probes have the same limiting Wick convention as `stepRCoef`. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] sites meshPotential BMS.potential Q.weighted localQ
  System.run Shell.covariance Shell.fluctuation FSp.clos extractR meshExtract

variable {ε κ c : ℝ} {L : ℕ} {v : Bulk} {w : WeightedKernels}

lemma coef_eq (F : ℝ → ℝ) (L : ℕ) (ε : ℝ) (P : Measure Sm) (v : Bulk) (w : WeightedKernels) :
    continuumProbe F (power ε) L P v =
      stepRCoef L ε (continuumCov F (power ε)) P (v.input w) := by
  unfold continuumProbe stepRCoef
  rw [Contour.dimension,show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring]
  rfl

theorem mesh_counters {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (he : ε ∈ Ioc (0:ℝ) (1/5))
    (ho : Odd L) (hl : 1 < (L:ℝ)) {P : Measure Sm} [IsProbabilityMeasure P]
    (hP : Shell.Gaussian (Shell.limitKernel F (power ε) (Ioc 1 L)) P)
    (hk' : κ ∈ Ioc 0 (probe_limit hs hr hB hF hn).choose) {N g m : ℝ}
    {k : ℕ → ℕ} (ht : Tendsto k atTop atTop) :
    let S := actual hs hn ho he κ c
    1 ≤ (S.late 0).h → S.CriticalOrbit N g m → v.InRange (S.late 0) →
    Approaches atTop (S.run g m) v →
    Counters L (fun n => layer S g m (k n))
      (continuousLayer L ε (continuumCov F (power ε)) P (v.input w)) := by
  intro S hh hcrit hbox H
  let s := power ε
  let D := continuumCov F s
  let V := v.input w
  let b' := stepRCoef L ε D P V
  let g' := ((L:ℝ)^ε : ℝ) * (v.g : ℂ)
  have hv := approach_comp H ht
  have hpr := (probe_limit hs hr hB hF hn).choose_spec.2 κ hk' ho hl he hh hP ht hcrit hbox hv
  have hb (X) (hx : IsPoly L 0 X) (j) :
      Tendsto (fun n => readout S g m (k n) X j) atTop (𝓝 (b' X j)) := by
    have h := hpr X hx j
    rw [coef_eq F L ε P v w] at h
    simpa only [readout,b,C,d,Contour.dimension,Contour.ct,Contour.cov] using! h
  have hg : Tendsto (fun n => coupling S g m (k n)) atTop (𝓝 g') := by
    simp only [coupling,d,Contour.dimension,scalePower,Nat.cast_ofNat,BMS.Order.StepReg.scale_four]
    exact hv.1.const_mul _
  constructor
  · intro Z hz W hw x hx r hr' φ ψ hφ
    have h := counter_limit hn (power_interval he) ho hl (ht.comp hr') (hg.comp hr')
      (fun X hX j => (hb X hX j).comp hr') hz (hφ Z) hw x
    simp only [Step.counter_one,dif_pos hx,restrict,restrictField_restrictSmooth,
      Function.comp_def] at h
    rw [Contour.dimension] at h
    simp only [layer,localFull,extraction,continuousLayer,stepF₀,stepF₁]
    unfold C d
    rw [Contour.dimension]
    exact h
  intro x
  have h := vacuum_limit hn (power_interval he) ho hl ht hg hb x
  simp only [Step.vacuum_one] at h
  rw [Contour.dimension] at h
  simp only [layer,localZero,continuousLayer,stepF₀]
  unfold C d
  rw [Contour.dimension]
  exact h

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
