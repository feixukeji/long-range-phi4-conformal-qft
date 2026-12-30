import ConformalPhi4.Limit.FiniteWard
import ConformalPhi4.Limit.Endpoints
import ConformalPhi4.Limit.Shift

/-! (6.2) 左端。把微分移到测试函数，再换回物理坐标。
支集在内球中时，包括支集边界在内都没有额外截断项。 -/
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (VF BC XX int_bc)
open BMS.FluctuationLaw (smearSource)

variable {v : Fin 3 → E3 → ℝ} {s χ : E3 → ℝ} {Δ a Λ : ℝ} {f k : Test}

def adj (Δ : ℝ) (v : Fin 3 → E3 → ℝ) (s j : E3 → ℝ) (x : E3) :=
  -fderiv ℝ j x (fun ν => v ν x) + (Δ-3) * s x * j x

theorem variation_adjoint (Δ : ℝ) (hv : VF v s χ) (j φ : Sm) :
    variation Δ v s j φ = smearSource (adj Δ v s j) φ := by
  let w := fun ν x => v ν x * (j : E3 → ℝ) x
  let d := fun ν x => fderiv ℝ (w ν) x (Pi.single ν 1)
  have hw (ν) : ContDiff ℝ 1 (w ν) := (hv.smooth ν).mul (sm1 j)
  have cs (ν) : HasCompactSupport (w ν) := (hv.cs ν).mul_right
  have hd (ν) : BC (d ν) := BC.ofCont
    (((hw ν).continuous_fderiv (by simp)).clm_apply continuous_const)
    ((cs ν).fderiv_apply (𝕜 := ℝ) _)
  have hb (ν) : BC (w ν) := BC.ofCont (hw ν).continuous (cs ν)
  have hi (ν) : Integrable (fun x => w ν x * (pd ν φ : E3 → ℝ) x) :=
    int_bc (hb ν) (sm_cont _)
  have hi' (ν) : Integrable (fun x => d ν x * (φ : E3 → ℝ) x) := int_bc (hd ν) (sm_cont _)
  have e (ν) : (∫ x, w ν x * (pd ν φ : E3 → ℝ) x) =
      -∫ x, d ν x * (φ : E3 → ℝ) x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := w ν)
      (g := (φ : E3 → ℝ)) (v := Pi.single ν 1) (hi' ν) (hi ν) (int_bc (hb ν) (sm_cont _))
      (fun x _ => (hw ν).differentiable (by simp) x) (fun x _ => sm_diff φ x)
  have hd' (x) : ∑ ν, d ν x = 3 * s x * (j : E3 → ℝ) x +
      fderiv ℝ (j : E3 → ℝ) x (fun ν => v ν x) := by
    rw [← hv.div,Ward1.dir_eq,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    unfold d w
    rw [fderiv_fun_mul ((hv.smooth ν).differentiable (by simp) x) (sm_diff j x),pd_apply]
    simp; ring
  let b := fun x => s x * (Δ * (j : E3 → ℝ) x * (φ : E3 → ℝ) x)
  have hbi : Integrable b :=
    int_bc hv.bcσ ((continuous_const.mul (sm_cont j)).mul (sm_cont φ))
  have eh (x) : (j : E3 → ℝ) x * XX v (fun y => Δ * s y) φ x =
      (∑ ν, w ν x * (pd ν φ : E3 → ℝ) x) + b x := by
    simp only [XX,w,b,mul_add,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  unfold variation smearSource
  simp_rw [eh]
  rw [integral_add (integrable_finsetSum _ fun ν _ => hi ν) hbi,
    integral_finsetSum _ fun ν _ => hi ν]
  simp_rw [e]
  rw [Finset.sum_neg_distrib,← integral_finsetSum _ fun ν _ => hi' ν,← integral_neg,
    ← integral_add (f := fun x => -(∑ ν, d ν x * (φ : E3 → ℝ) x)) (integrable_finsetSum _ fun ν _ => hi' ν).neg hbi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.sum_mul,hd']
  unfold b adj
  ring

def dual (Δ α : ℝ) (b : R3) (f : Test) (x : R3) :=
  -fderiv ℝ f x (α • x + xi b x) + (Δ-3) * (α+2*⟪b,x⟫) * f x

lemma dual_dilation (Δ : ℝ) (f : Test) (x : R3) :
    dual Δ 1 0 f x = -fderiv ℝ f x x + (Δ-3) * f x := by simp [dual,xi]

lemma dual_special (Δ : ℝ) (b : R3) (f : Test) (x : R3) :
    dual Δ 0 b f x = deltaStar Δ b f x := by
  simp only [dual,deltaStar,zero_smul,zero_add,show Module.finrank ℝ R3 = 3 by simp]
  push_cast; ring

theorem dual_compact {α : ℝ} {b : R3} (hf : HasCompactSupport f)
    (hk : ∀ x, k x = dual Δ α b f x) : HasCompactSupport k := by
  refine HasCompactSupport.intro hf fun x hx => ?_
  have e : fderiv ℝ f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
  simp [hk,dual,e,image_eq_zero_of_notMem_tsupport hx]

def bareTest (Λ Δ : ℝ) (f : Test) : Sm := scl (Λ⁻¹^(3-Δ)) Λ⁻¹ (raw f)

lemma bare_deriv (Λ Δ : ℝ) (f : Test) (x d : E3) :
    fderiv ℝ (bareSource Λ Δ f) x d =
      Λ⁻¹^(3-Δ) * fderiv ℝ f (Λ⁻¹ • euclid x) (Λ⁻¹ • euclid d) := by
  let U : E3 →L[ℝ] R3 := Λ⁻¹ • euclid.toContinuousLinearMap
  have he : bareSource Λ Δ f = fun x => Λ⁻¹^(3-Δ) * f (U x) := by
    funext x; rw [bareSource,nextSource,Function.comp_apply,map_smul]; rfl
  have hd := (show DifferentiableAt ℝ f (U x) from f.differentiableAt).hasFDerivAt.comp x U.hasFDerivAt
  rw [he,show (fun x => Λ⁻¹^(3-Δ) * f (U x)) = fun x => Λ⁻¹^(3-Δ) * (f ∘ U) x from rfl,
    (hd.const_mul _).fderiv]
  rfl

theorem adj_scaled (ha : 0 < a) (hΛ : 0 < Λ) (α : ℝ) (b : R3)
    (hf : ∀ x ∈ tsupport f, Λ * ‖x‖ ≤ a/8) (hk : ∀ x, k x = dual Δ α b f x) :
    adj Δ (truncated ha α (Λ⁻¹ • b)) (sigma ha α (Λ⁻¹ • b)) (bareSource Λ Δ f) =
      bareSource Λ Δ k := by
  funext x
  let z := Λ⁻¹ • euclid x
  have hf' : bareSource Λ Δ f x = Λ⁻¹^(3-Δ) * f z := by
    rw [bareSource,nextSource,Function.comp_apply,map_smul]
  have hk' : bareSource Λ Δ k x = Λ⁻¹^(3-Δ) * dual Δ α b f z := by
    rw [bareSource,nextSource,Function.comp_apply,map_smul,hk]
  rw [adj,bare_deriv,hf',hk']
  by_cases hz : z ∈ tsupport f
  · have hx : ‖euclid x‖ ≤ a/8 := by
      have e := hf z hz
      rw [show z = Λ⁻¹ • euclid x from rfl,norm_smul,Real.norm_of_nonneg
        (inv_pos.mpr hΛ).le,mul_inv_cancel_left₀ hΛ.ne'] at e
      exact e
    obtain ⟨he,hs⟩ := truncated_inside ha α (Λ⁻¹ • b) hx
    have hv : euclid (fun ν => truncated ha α (Λ⁻¹ • b) ν x) = Λ • (α • z + xi b z) := by
      ext ν
      change truncated _ _ _ ν x = Λ * _
      rw [he,gen_scaled _ _ hΛ]; rfl
    rw [hv,inv_smul_smul₀ hΛ.ne',hs,real_inner_smul_left]
    unfold dual z
    rw [real_inner_smul_right]
    ring
  · have e : fderiv ℝ f z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)
    change -(_ * fderiv ℝ f z _) + _ = _
    simp [dual,e,image_eq_zero_of_notMem_tsupport hz]

theorem variation_scaled (ha : 0 < a) (hΛ : 0 < Λ) (α : ℝ) (b : R3)
    (hf : ∀ x ∈ tsupport f, Λ * ‖x‖ ≤ a/8) (hk : ∀ x, k x = dual Δ α b f x) (φ : Sm) :
    variation Δ (truncated ha α (Λ⁻¹ • b)) (sigma ha α (Λ⁻¹ • b))
      (bareSource Λ Δ f) φ = smearSource (bareSource Λ Δ k) φ := by
  rw [← adj_scaled ha hΛ α b hf hk]
  exact variation_adjoint Δ (truncated_vf ..) (bareTest Λ Δ f) φ

end
end ConformalPhi4.Limit
