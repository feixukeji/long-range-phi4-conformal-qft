import ConformalPhi4.Limit.IsLimit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! 伸缩轨道的切向量。对坐标偏导逐字验证时间微分公式。 -/
open MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Classical
open Abstract (scale scale_apply)
variable {Δ t a : ℝ} {f k : Test}

lemma dual_cs (Δ α : ℝ) (b : R3) (hf : HasCompactSupport f) :
    HasCompactSupport (dual Δ α b f) := by
  refine HasCompactSupport.intro hf fun x hx => ?_
  have e : fderiv ℝ f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
  simp [dual,e,image_eq_zero_of_notMem_tsupport hx]

lemma dual_smooth (Δ α : ℝ) (b : R3) (f : Test) : ContDiff ℝ ∞ (dual Δ α b f) := by
  have h : ContDiff ℝ ∞ (xi b) := by
    unfold xi
    exact (((contDiff_const.inner ℝ contDiff_id).const_smul (2:ℝ)).smul contDiff_id).sub
      ((contDiff_norm_sq ℝ).smul contDiff_const)
  have hc : ContDiff ℝ ∞ (fun x : R3 => α • x) := contDiff_id.const_smul α
  exact (((f.smooth' |>.fderiv_right (m := ∞) (by simp)).clm_apply
    (hc.add h)).neg).add
      ((contDiff_const.mul (contDiff_const.add
        (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)))).mul f.smooth')

def direction (Δ α : ℝ) (b : R3) (f : Test) : Test :=
  if hf : HasCompactSupport f then (dual_cs Δ α b hf).toSchwartzMap (dual_smooth Δ α b f)
  else 0

lemma direction_apply (Δ α : ℝ) (b : R3) (hf : HasCompactSupport f) (x : R3) :
    direction Δ α b f x = dual Δ α b f x := by rw [direction,dif_pos hf]; rfl

lemma direction_compact (Δ α : ℝ) (b : R3) (hf : HasCompactSupport f) :
    HasCompactSupport (direction Δ α b f) := dual_compact hf (direction_apply _ _ _ hf)

abbrev tangent (Δ : ℝ) := direction Δ 1 0

lemma raw_scale (Δ t : ℝ) (f : Test) :
    raw (scale Δ t f) = scl ((Real.exp t)^(Δ-3)) (Real.exp t)⁻¹ (raw f) := by
  ext x
  change scale Δ t f (euclid x) = _ * f (euclid _)
  rw [scale_apply,map_smul euclid]

lemma scale_cs (Δ t : ℝ) (hf : HasCompactSupport f) : HasCompactSupport (scale Δ t f) :=
  HasCompactSupport.mul_left (f := fun _ => (Real.exp t)^(Δ-3))
    (hf.comp_homeomorph (Abstract.dil t).toHomeomorph)

lemma raw_tangent (Δ : ℝ) (hf : HasCompactSupport f) (x : E3) :
    (raw (tangent Δ f) : E3 → ℝ) x =
      -fderiv ℝ (raw f : E3 → ℝ) x x + (Δ-3) * (raw f : E3 → ℝ) x := by
  change direction Δ 1 0 f (euclid x) = _
  have h := (show DifferentiableAt ℝ f (euclid x) from f.differentiableAt).hasFDerivAt
  have he : fderiv ℝ (raw f : E3 → ℝ) x =
      (fderiv ℝ f (euclid x)).comp euclid.toContinuousLinearMap :=
    (h.comp _ euclid.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [direction_apply _ _ _ hf,dual_dilation,he]; rfl

lemma tangent_scale (Δ t : ℝ) (hf : HasCompactSupport f) :
    tangent Δ (scale Δ t f) = scale Δ t (tangent Δ f) := by
  ext x
  have h := (show DifferentiableAt ℝ f (Abstract.dil t x) from f.differentiableAt).hasFDerivAt
  have e : fderiv ℝ (scale Δ t f) x = (Real.exp t)^(Δ-3) •
      (fderiv ℝ f (Abstract.dil t x)).comp (Abstract.dil t).toContinuousLinearMap :=
    ((h.comp x (Abstract.dil t).toContinuousLinearMap.hasFDerivAt).const_mul _).fderiv
  rw [tangent,direction_apply _ _ _ (scale_cs _ _ hf),dual_dilation,e,scale_apply,scale_apply,
    direction_apply _ _ _ hf,dual_dilation,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply]
  change -(_ * fderiv ℝ f ((Real.exp t)⁻¹ • x) ((Real.exp t)⁻¹ • x)) + _ = _
  ring

lemma pd_euler {u v : Sm} (ha : ∀ x : E3, (v : E3 → ℝ) x =
    -fderiv ℝ (u : E3 → ℝ) x x + a * (u : E3 → ℝ) x) (ν : Fin 3) (x : E3) :
    (pd ν v : E3 → ℝ) x =
      -fderiv ℝ (pd ν u : E3 → ℝ) x x + (a-1) * (pd ν u : E3 → ℝ) x := by
  have hs : IsSymmSndFDerivAt ℝ (u : E3 → ℝ) x :=
    (sm u).contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hd := (((sm u).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h := (hd.clm_apply (hasFDerivAt_id x)).neg.add ((sm_diff u x).hasFDerivAt.const_mul a)
  have he : (pd ν u : E3 → ℝ) = fun y => fderiv ℝ (u : E3 → ℝ) y (ev ν) := rfl
  have h' := hd.clm_apply (hasFDerivAt_const (ev ν) x)
  have hh : (v : E3 → ℝ) = (-(fun y => fderiv ℝ (u : E3 → ℝ) y (id y)) + fun y => a * (u : E3 → ℝ) y) := funext ha
  rw [pd_apply,hh,h.fderiv,he,h'.fderiv]
  simp [ev,hs (Pi.single ν 1) x]
  ring

lemma pw_tangent (Δ : ℝ) (hf : HasCompactSupport f) (l : List (Fin 3)) (x : E3) :
    (pw l (raw (tangent Δ f)) : E3 → ℝ) x =
      -fderiv ℝ (pw l (raw f) : E3 → ℝ) x x +
        (Δ-3-l.length) * (pw l (raw f) : E3 → ℝ) x := by
  induction l generalizing x with
  | nil => simpa using raw_tangent Δ hf x
  | cons ν l ih =>
    rw [pw_cons,pw_cons,pd_euler ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

lemma scale_word (Δ t : ℝ) (f : Test) (l : List (Fin 3)) (x : E3) :
    (pw l (raw (scale Δ t f)) : E3 → ℝ) x =
      Real.exp (t * (Δ-3-l.length)) * (pw l (raw f) : E3 → ℝ) (Real.exp (-t) • x) := by
  rw [raw_scale,pw_scl,scl_apply,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_neg,
    ← Real.exp_nat_mul,← Real.exp_add]
  congr 2
  ring

theorem scale_deriv (Δ t : ℝ) (hf : HasCompactSupport f) (l : List (Fin 3)) (x : E3) :
    HasDerivAt (fun s => (pw l (raw (scale Δ s f)) : E3 → ℝ) x)
      ((pw l (raw (scale Δ t (tangent Δ f))) : E3 → ℝ) x) t := by
  let a : ℝ := Δ-3-l.length
  let z := Real.exp (-t) • x
  have h : HasDerivAt (fun s => Real.exp (-s) • x) (-z) t := by
    simpa [z] using ((hasDerivAt_id' t).neg.exp.smul_const x)
  have ht := (sm_diff (pw l (raw f)) z).hasFDerivAt.comp_hasDerivAt t h
  have he := (((hasDerivAt_id' t).mul_const a).exp).mul ht
  simp only [scale_word,pw_tangent Δ hf]
  convert! he using 1
  simp only [Function.comp_apply,map_neg,z,a]
  ring

end
end ConformalPhi4.Limit
