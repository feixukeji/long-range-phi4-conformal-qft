import ConformalQFT.WightmanVitali
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.ContinuousMap.Compact

/-! Cauchy integration with compact parameters. The resolvent of the
coordinate function on a circle supplies the analytic Cauchy kernel. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped Real
namespace ConformalQFT.Spacetime.Wick.Cauchy
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Type} [TopologicalSpace K] [CompactSpace K] {r : ℝ}

abbrev Rim (r : ℝ) := ↥(Metric.sphere (0:ℂ) r)

private def onRim (f : C(Rim r,H)) (z : ℂ) : H := by
  classical
  exact if h : z ∈ Metric.sphere (0:ℂ) r then f ⟨z,h⟩ else 0

omit [NormedSpace ℂ H] in
private lemma rim_val (f : C(Rim r,H)) (z : ℂ) (hz : z ∈ Metric.sphere (0:ℂ) r) :
    onRim f z = f ⟨z,hz⟩ := by classical rw [onRim,dif_pos hz]

omit [NormedSpace ℂ H] in
private lemma rim_int (hr : 0 < r) (f : C(Rim r,H)) : CircleIntegrable (onRim f) 0 r := by
  apply ContinuousOn.circleIntegrable hr.le
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun z => (rim_val f _ z.property).symm

def integral (hr : 0 < r) : C(Rim r,H) →L[ℂ] H := by
  let I : C(Rim r,H) →ₗ[ℂ] H := {
    toFun f := (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(0,r), onRim f z
    map_add' f g := by
      rw [← smul_add,← circleIntegral.integral_add (rim_int hr f) (rim_int hr g)]
      exact congrArg (_ • ·) (circleIntegral.integral_congr hr.le
        (fun z hz => by simp only [rim_val _ _ hz,ContinuousMap.add_apply]))
    map_smul' c f := by
      rw [RingHom.id_apply,smul_comm c,← circleIntegral.integral_smul c]
      exact congrArg (_ • ·) (circleIntegral.integral_congr hr.le
        (fun z hz => by simp only [rim_val _ _ hz,ContinuousMap.smul_apply])) }
  exact I.mkContinuous r (fun f => circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    hr.le (fun z hz => (rim_val f z hz).symm ▸ f.norm_coe_le_norm ⟨z,hz⟩))

def integrate (hr : 0 < r) : C(K × Rim r,H) →L[ℂ] C(K,H) := by
  let I : C(K × Rim r,H) →ₗ[ℂ] C(K,H) := {
    toFun f := ⟨fun k => integral hr (f.curry k),(integral hr).continuous.comp f.curry.continuous⟩
    map_add' f g := by
      apply ContinuousMap.ext
      intro k
      exact (integral hr).map_add (f.curry k) (g.curry k)
    map_smul' c f := by
      apply ContinuousMap.ext
      intro k
      exact (integral hr).map_smul c (f.curry k) }
  refine I.mkContinuous ‖integral (H := H) hr‖ fun f =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun k => ?_
  exact ((integral hr).le_opNorm (f.curry k)).trans (mul_le_mul_of_nonneg_left
    ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr (fun z => f.norm_coe_le_norm (k,z)))
    (norm_nonneg _))

def coordinate (K : Type) [TopologicalSpace K] (r : ℝ) : C(K × Rim r,ℂ) :=
  ⟨fun z => z.2.val,continuous_snd.subtype_val⟩

def resolvent (K : Type) [TopologicalSpace K] (r : ℝ) (z : ℂ) :=
  Ring.inverse (coordinate K r - z • (1 : C(K × Rim r,ℂ)))

lemma coordinate_unit (K : Type) [TopologicalSpace K] {z : ℂ} (hz : ‖z‖ < r) :
    IsUnit (coordinate K r - z • (1 : C(K × Rim r,ℂ))) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro p
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,
    mul_one,coordinate,ContinuousMap.coe_mk]
  exact sub_ne_zero.mpr (fun h => hz.ne (h ▸ mem_sphere_zero_iff_norm.mp p.2.property))

omit [CompactSpace K] in
lemma resolvent_value {z : ℂ} (hz : ‖z‖ < r) (p : K × Rim r) :
    resolvent K r z p = (p.2.val-z)⁻¹ := by
  have he := congrArg (fun f : C(K × Rim r,ℂ) => f p)
    (Ring.mul_inverse_cancel _ (coordinate_unit K hz))
  change (coordinate K r p - z*1) * resolvent K r z p = 1 at he
  rw [mul_one] at he
  exact eq_inv_of_mul_eq_one_right he

lemma resolvent_analytic (K : Type) [TopologicalSpace K] [CompactSpace K] (hr : 0 < r) :
    AnalyticAt ℂ (resolvent K r) 0 := by
  have h := coordinate_unit K (show ‖(0:ℂ)‖ < r by simpa)
  exact (analyticAt_inverse (𝕜 := ℂ) h.unit).comp
    (f := fun z => coordinate K r - z • (1 : C(K × Rim r,ℂ)))
    (analyticAt_const.sub (analyticAt_id.smul analyticAt_const))

lemma smul_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {f : E → C(K,ℂ)} {g : E → C(K,H)}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => f y • g y) x := by
  have : IsBoundedSMul C(K,ℂ) C(K,H) := IsBoundedSMul.of_norm_smul_le fun a b =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun k => by
      rw [ContinuousMap.smul_apply',norm_smul]
      exact mul_le_mul (a.norm_coe_le_norm k) (b.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _)
  have : IsScalarTower ℂ C(K,ℂ) C(K,H) := ⟨fun a b c => ContinuousMap.ext fun _ =>
    smul_assoc a (b _) (c _)⟩
  exact hf.smul hg

lemma reproduce [CompleteSpace H] (hr : 0 < r) {g : ℂ → H} {z : ℂ} (hz : ‖z‖ < r)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 r))
    (F : C(K × Rim r,H)) (k : K) (he : ∀ u : Rim r, F (k,u) = g u) :
    integrate hr (resolvent K r z • F) k = g z := by
  change (2 * π * Complex.I : ℂ)⁻¹ •
    (∮ w in C(0,r), onRim ((resolvent K r z • F).curry k) w) = g z
  have hd := (hg.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  refine Eq.trans ?_ (hd.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr hz))
  refine congrArg (_ • ·) (circleIntegral.integral_congr hr.le fun w hw => ?_)
  rw [rim_val _ _ hw]
  change resolvent K r z (k,⟨w,hw⟩) • F (k,⟨w,hw⟩) = _
  rw [he,resolvent_value hz]

end
end ConformalQFT.Spacetime.Wick.Cauchy
