import ConformalPhi4.Point.Laplace
import ConformalPhi4.Point.Mirror
import ConformalPhi4.Point.RotationWard
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! 沿法向量曲线改变反射。其右对数导数为简单反对称算子，
因此由旋转 Ward 恒等式知 Laplace 变换不变。再用 Cartan–Dieudonné 定理。 -/
open MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC Limit
open Abstract (lap)
set_option maxHeartbeats 1200000

variable {ν : Law} {Δ : ℝ} {f : Test} {u : ℝ → R3}

lemma mirror_curve (hu : ContDiff ℝ ∞ u) (hn : ∀ t, u t ≠ 0)
    (hf : HasCompactSupport f) : Curve (fun t => pull (refl (u t)) f) := by
  constructor
  · simp only [pull_apply,refl_apply]
    have h : ContDiff ℝ ∞ (fun p : ℝ × R3 => u p.1) := hu.comp contDiff_fst
    exact f.smooth'.comp (contDiff_snd.sub
      ((contDiff_const.mul ((h.inner ℝ contDiff_snd).div (h.norm_sq (𝕜 := ℝ))
        fun p => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn p.1)))).smul h))
  obtain ⟨R,hR⟩ := hf.isBounded.subset_closedBall (0:R3)
  refine ⟨_,isCompact_closedBall (0:R3) R,fun t =>
    closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall⟩
  have h := hR (subset_tsupport f (show refl (u t) x ∈ Function.support f from hx))
  simpa only [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] using h

lemma mirror_velocity {t : ℝ} {b : R3} (hd : HasDerivAt u b t)
    (hn : u t ≠ 0) (x : R3) :
    HasDerivAt (fun s => refl (u s) x)
      ((-2 / ‖u t‖ ^ 2) • refl (u t) (spin (u t) b x)) t := by
  have h0 := norm_ne_zero_iff.mpr hn
  have hh := (((hd.inner ℝ (hasDerivAt_const t x)).div hd.norm_sq
    (pow_ne_zero 2 h0)).const_mul 2).smul hd
  simp only [refl_apply]
  convert! (hasDerivAt_const t x).sub hh using 1
  simp only [spin,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,
    inner_zero_right,zero_add,zero_sub]
  ext i
  simp only [PiLp.sub_apply,PiLp.neg_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Pi.div_apply]
  field_simp
  ring

lemma mirror_test_velocity {t : ℝ} {b : R3} (hd : HasDerivAt u b t)
    (hn : u t ≠ 0) (f : Test) (x : R3) :
    HasDerivAt (fun s => pull (refl (u s)) f x)
      ((-2 / ‖u t‖ ^ 2) * fderiv ℝ (pull (refl (u t)) f) x (spin (u t) b x)) t := by
  have h := (show DifferentiableAt ℝ f (refl (u t) x) from f.differentiableAt).hasFDerivAt
  have e : fderiv ℝ (pull (refl (u t)) f) x =
      (fderiv ℝ f (refl (u t) x)).comp (refl (u t)).toContinuousLinearEquiv.toContinuousLinearMap :=
    (h.comp x (refl (u t)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  have h' := h.comp_hasDerivAt t (mirror_velocity hd hn x)
  rw [map_smul,smul_eq_mul] at h'
  rw [e]
  exact h'

variable [IsProbabilityMeasure ν]

theorem mirror_laplace (tr : ∀ a, Invariant ν (shiftTest a)) (hw : DExpWard Δ ν)
    (hb : LapBound ν) (hu : ContDiff ℝ ∞ u) (hn : ∀ t, u t ≠ 0)
    (hf : HasCompactSupport f) (t s : ℝ) :
    lap ν (pull (refl (u t)) f) = lap ν (pull (refl (u s)) f) := by
  let F := fun r => pull (refl (u r)) f
  have hF : Curve F := mirror_curve hu hn hf
  obtain ⟨G,hG,hD⟩ := hF.derivative
  have hz (r : ℝ) : HasDerivAt (fun y => lap ν (F y)) 0 r := by
    have hd := (hu.differentiable (by simp) r).hasDerivAt
    have h := hF.laplace_deriv hG hD hw.1 hb r
    rw [rotation_ward tr hw (hF.compact r) (u r) (deriv u r) (-2 / ‖u r‖ ^ 2)
      (fun x => (hD r x).unique (mirror_test_velocity hd (hn r) f x))] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun r => (hz r).differentiableAt)
    (fun r => (hz r).deriv) t s

private lemma refl_collinear {a b : R3} {t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : a + t • (b-a) = 0) : refl b = refl a := by
  have ht' : t ≠ 0 := by rintro rfl; simp [ha] at ht
  have he : b = (1 - t⁻¹) • a := by
    rw [sub_smul,one_smul]
    have h := congrArg (fun z : R3 => t⁻¹ • z) (eq_neg_of_add_eq_zero_left ht)
    simp only [smul_neg,inv_smul_smul₀ ht'] at h
    rw [h]; abel
  have hc : 1 - t⁻¹ ≠ 0 := fun hc => hb (by rw [he,hc,zero_smul])
  rw [he]
  exact congrArg (fun W : Submodule ℝ R3 => Wᗮ.reflection)
    (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) a)

theorem refl_laplace (tr : ∀ a, Invariant ν (shiftTest a)) (hw : DExpWard Δ ν)
    (hb : LapBound ν) (hr : Invariant ν (pull swap12)) (hf : HasCompactSupport f)
    (b : R3) : lap ν (pull (refl b) f) = lap ν f := by
  by_cases h : b = 0
  · rw [h,show pull (refl 0) f = f by ext x; simp [pull_apply,refl_apply]]
  have ha : normal ≠ 0 := fun he => by have := normal_sq; simp [he] at this
  refine Eq.trans ?_ (hr.lap_eq f)
  let u := fun t : ℝ => normal + t • (b-normal)
  by_cases hn : ∀ t, u t ≠ 0
  · have hu : ContDiff ℝ ∞ u := contDiff_const.add (contDiff_id.smul contDiff_const)
    simpa [u,swap12] using mirror_laplace tr hw hb hu hn hf 1 0
  push Not at hn
  obtain ⟨t,ht⟩ := hn
  rw [refl_collinear (t := t) ha h ht]
  rfl

theorem orthogonal (tr : ∀ a, Invariant ν (shiftTest a)) (hw : DExpWard Δ ν)
    (hb : LapBound ν) (hr : Invariant ν (pull swap12)) (A : R3 ≃ₗᵢ[ℝ] R3) :
    Invariant ν (pull A) := by
  refine Invariant.of_lap hw.1 ?_
  obtain ⟨l,-,hl⟩ := A.reflections_generate_dim
  change A = (l.map refl).prod at hl
  subst A
  induction l with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    intro f hf
    rw [List.map_cons,List.prod_cons]
    exact (ih _ (pull_cs (refl a) hf)).trans (refl_laplace tr hw hb hr hf a)

end
end ConformalPhi4.Point
