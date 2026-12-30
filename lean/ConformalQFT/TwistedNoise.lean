import ConformalQFT.MeshTranslation
import ConformalQFT.MeshGaussian
import ConformalQFT.MeshFluctuation
import ConformalPhi4.Volume.Restriction

/-! The finite Gaussian vectors with antiperiodic extension, followed by
the same compactly supported cardinal interpolation as on the full grid. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Filter Topology ProbabilityTheory Set ConformalPhi4 Flow Flow.FC BMS
open scoped SchwartzMap FourierTransform
open private latticeMarginal lattice_mean lattice_second from ConformalQFT.MeshProcess
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
set_option Elab.async false

variable {N : ℕ} {c : Site → ℝ} {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hN : Odd N)

lemma period_shift (N : ℕ) (c : Site → ℝ) (z w : Site) :
    period N c (z+N • w) = (-1:ℝ)^(w 1)*period N c z := by
  unfold period
  rw [← (Equiv.addRight w).tsum_eq,← tsum_mul_left]
  refine tsum_congr fun v => ?_
  simp only [Equiv.coe_addRight,Pi.add_apply,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),
    smul_add,add_sub_add_right_eq_sub]
  ring

def signedCoordinates (hN : Odd N) (c : Site → ℝ) : State :=
  (latticeMarginal c (cube (N/2))).map (extend hN)

instance signedCoordinates_probability (c : Site → ℝ) : IsProbabilityMeasure (signedCoordinates hN c) :=
  Measure.isProbabilityMeasure_map (extend_continuous hN).measurable.aemeasurable

lemma signed_gaussian (c : Site → ℝ) :
    IsGaussianProcess (fun z (σ : Spin) => σ z) (signedCoordinates hN c) := by
  refine ⟨fun I => ⟨?_⟩⟩
  change IsGaussian ((signedCoordinates hN c).map (Finset.restrict (π := fun _ => ℝ) I))
  rw [signedCoordinates,Measure.map_map (Finset.measurable_restrict _)
    (extend_continuous hN).measurable]
  let T : Coordinates N →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i =>
    sign N i.val • ContinuousLinearMap.proj (residue hN i.val)
  change IsGaussian ((latticeMarginal c (cube (N/2))).map T)
  infer_instance

lemma signed_mean (c : Site → ℝ) (z : Site) :
    (∫ σ, σ z ∂signedCoordinates hN c) = 0 := by
  rw [signedCoordinates,integral_map (extend_continuous hN).measurable.aemeasurable
    (measurable_pi_apply z).aestronglyMeasurable]
  simp only [extend,integral_const_mul,lattice_mean,mul_zero]

include hN in
lemma signed_kernel (hc : ∀ z w, c (z+N • w) = (-1:ℝ)^(w 1)*c z) (x y : Site) :
    sign N x * sign N y * c ((residue hN x).val - (residue hN y).val) = c (x-y) := by
  have h := hc ((residue hN x).val - (residue hN y).val) (blockIndex N x - blockIndex N y)
  rw [smul_sub,sub_add_sub_comm,residue_add,residue_add,Pi.sub_apply,
    sub_eq_add_neg (blockIndex N x 1),zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),
    zpow_neg,← inv_zpow,inv_neg,inv_one] at h
  exact h.symm

lemma signed_cov (hp : (onBox N c).PosSemidef)
    (hc : ∀ z w, c (z+N • w) = (-1:ℝ)^(w 1)*c z) (x y : Site) :
    (∫ σ, σ x*σ y ∂signedCoordinates hN c) = c (x-y) := by
  rw [signedCoordinates,integral_map (f := fun σ : Spin => σ x * σ y)
    (extend_continuous hN).measurable.aemeasurable (by fun_prop)]
  simp only [extend,mul_mul_mul_comm (sign N x) _ (sign N y),integral_const_mul]
  rw [lattice_second (c := c) (I := cube (N/2)) hp]
  exact signed_kernel hN hc x y

def twistedField (T : ℝ) (φ : Sm) : Prop :=
  ∀ x : R3, ∀ w : Site, DCutoff.eval φ (x + DCutoff.shift T w) =
    (-1:ℝ)^(w 1)*DCutoff.eval φ x

lemma smooth_twisted {d T : ℝ} (hd : 0 < d) (ht : T = d*N) (σ : Coordinates N) :
    twistedField T (smoothField hs d (extend hN σ)) := by
  intro x w
  have h (z : Site) :
      coeff K d (x+DCutoff.shift T w) (z+N • w) = coeff K d x z := by
    unfold coeff
    refine Finset.prod_congr rfl fun j _ => congrArg K ?_
    change (x j + T*(w j:ℝ))/d - ((z j + N • (w j):ℤ):ℝ) = _
    rw [ht,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  change interpolate K d (extend hN σ) (x+DCutoff.shift T w) = _ * interpolate K d (extend hN σ) x
  unfold interpolate
  rw [← (Equiv.addRight (N • w)).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun z => by rw [Equiv.coe_addRight,h,extend_shift,mul_left_comm]

def twistedNoise (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (hN : Odd N) (d : ℝ) (c : Site → ℝ) :=
  smoothLaw hs d (signedCoordinates hN c)

instance noise_probability (d : ℝ) (c : Site → ℝ) :
    IsProbabilityMeasure (twistedNoise hs hN d c) := by unfold twistedNoise; infer_instance

lemma noise_map (d : ℝ) (c : Site → ℝ) :
    twistedNoise hs hN d c =
      (gaussian N c).map (fun x => smoothField hs d (extend hN x.ofLp)) := by
  rw [twistedNoise,smoothLaw,signedCoordinates,Measure.map_map (smoothField_measurable hs d)
    (extend_continuous hN).measurable,latticeMarginal,Measure.map_map
    ((smoothField_measurable hs d).comp (extend_continuous hN).measurable)
    (MeasurableEquiv.measurable _)]
  rfl

lemma twisted_measurable (T : ℝ) : MeasurableSet {φ : Sm | twistedField T φ} := by
  let S := {φ : Sm | twistedField T φ}
  have hm : MeasurableSet S := by
    let E := TopologicalSpace.denseSeq R3
    have he : S = ⋂ (n : ℕ) (w : Site), {φ : Sm |
        DCutoff.eval φ (E n + DCutoff.shift T w) = (-1:ℝ)^(w 1) * DCutoff.eval φ (E n)} := by
      ext φ
      simp only [S,mem_ofPred_eq,mem_iInter,twistedField]
      refine ⟨fun h n => h (E n),fun h x w => ?_⟩
      have hcont : Continuous (DCutoff.eval φ) :=
        (sm_cont φ).comp (PiLp.continuous_ofLp _ _)
      have heq : (fun y => DCutoff.eval φ (y + DCutoff.shift T w)) =
          fun y => (-1:ℝ)^(w 1) * DCutoff.eval φ y :=
        (TopologicalSpace.denseRange_denseSeq R3).equalizer
          (hcont.comp (continuous_id.add continuous_const)) (continuous_const.mul hcont)
          (funext fun n => h n w)
      exact congrFun heq x
    rw [he]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (ev_meas_at _) (measurable_const.mul (ev_meas_at _))
  exact hm

lemma noise_twisted {d T : ℝ} (hd : 0 < d) (ht : T = d*N) (c : Site → ℝ) :
    ∀ᵐ φ ∂twistedNoise hs hN d c, twistedField T φ := by
  rw [noise_map]
  exact (ae_map_iff ((smoothField_measurable hs d).comp
    ((extend_continuous hN).measurable.comp (PiLp.continuous_ofLp _ _).measurable)).aemeasurable
      (twisted_measurable T)).mpr (Eventually.of_forall fun _ => smooth_twisted hs hN hd ht _)

lemma twisted_gaussian (d : ℝ) (c : Site → ℝ) :
    IsGaussianProcess (fun x φ => DCutoff.eval φ x) (twistedNoise hs hN d c) := by
  have h := partial_process hs (signed_gaussian hN c) d 0
  simp only [pa_zero] at h
  exact h.comp_right (WithLp.ofLp : R3 → E3)

lemma twisted_mean (d : ℝ) (c : Site → ℝ) (x : R3) :
    (∫ φ, DCutoff.eval φ x ∂twistedNoise hs hN d c) = 0 := by
  simpa only [pa_zero] using! partial_mean hs (signed_gaussian hN c) (signed_mean hN c) d 0 x.ofLp

lemma twisted_values (d : ℝ) (hp : (onBox N c).PosSemidef)
    (hc : ∀ z w, c (z+N • w) = (-1:ℝ)^(w 1)*c z) (x y : R3) :
    (∫ φ, DCutoff.eval φ x*DCutoff.eval φ y ∂twistedNoise hs hN d c) = liftCov K d c x y := by
  have hz (f : R3 → ℝ) (t : R3) : diff _ (axes 0) f t = f t := rfl
  simpa only [pa_zero,partialCov,mixed,hz] using!
    partial_covariance hs (signed_gaussian hN c) (signed_cov hN hp hc) d 0 0 x.ofLp y.ofLp

end
end ConformalQFT.Lattice.Mesh
