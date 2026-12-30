import ConformalPhi4.UV.Marked.Ratio
import ConformalPhi4.Volume.TiltField

/-! Volume.TiltJoint、TiltField 的非周期形式。只要求对角线上界。
特别地，协方差不必平移不变。 -/
open MeasureTheory Filter Topology ProbabilityTheory Finset
namespace ConformalPhi4.Flow.FC.UV.Marked
open BMS BMS.FluctuationLaw Volume Classical
open private limit_gaussian from ConformalPhi4.Volume.Moment
noncomputable section
set_option maxHeartbeats 1600000

structure Centered (γ : Measure Sm) (c : ℝ) : Prop where
  gauss : IsGaussianProcess (fun (x : E3) (ζ : Sm) => (ζ : E3 → ℝ) x) γ
  mean : ∀ x, ∫ ζ, (ζ : E3 → ℝ) x ∂γ = 0
  diag : ∀ x, (∫ ζ, ((ζ : E3 → ℝ) x)^2 ∂γ) ≤ c

namespace Centered
variable {γ : Measure Sm} [IsProbabilityMeasure γ] {c : ℝ} (h : Centered γ c)
    {j : E3 → ℝ} (hj : Ward1.BC j)
include h

omit [IsProbabilityMeasure γ] in
lemma mean_points (I : Finset E3) (p : StrongDual ℝ (I → ℝ)) :
    ∫ φ, p (points I φ) ∂γ = 0 := by
  have hg : HasGaussianLaw (points I) γ := h.gauss.hasGaussianLaw I
  rw [p.integral_comp_comm hg.integrable]
  suffices (∫ φ, points I φ ∂γ) = 0 by rw [this,map_zero]
  funext i
  exact ((ContinuousLinearMap.proj i : StrongDual ℝ (I → ℝ)).integral_comp_comm
    hg.integrable).symm.trans (h.mean i)

include hj
lemma joint (I : Finset E3) (p : StrongDual ℝ (I → ℝ)) (t : ℝ) :
    let X := smearSource j + fun φ => t * p (points I φ)
    HasGaussianLaw X γ ∧ ∫ ζ, X ζ ∂γ = 0 := by
  have hc : 0 ≤ c := (integral_nonneg fun _ => sq_nonneg _).trans (h.diag 0)
  have hg := h.gauss
  have hz := h.mean
  have hi (x : E3) := (hg.hasGaussianLaw_eval x).memLp_two
  have hb (x y : E3) : |∫ ζ, (ζ : E3 → ℝ) x * (ζ : E3 → ℝ) y ∂γ| ≤ c := by
    refine abs_integral_le_integral_abs.trans ?_
    refine le_trans (b := ∫ ζ, (((ζ : E3 → ℝ) x)^2 + ((ζ : E3 → ℝ) y)^2)/2 ∂γ) ?_ ?_
    · refine integral_mono ((hi x).integrable_mul (hi y)).abs
        (((hi x).integrable_sq.add (hi y).integrable_sq).div_const _) fun ζ => ?_
      dsimp only
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((ζ : E3 → ℝ) x + (ζ : E3 → ℝ) y),
        sq_nonneg ((ζ : E3 → ℝ) x - (ζ : E3 → ℝ) y)]
    · erw [integral_div,integral_add (hi x).integrable_sq (hi y).integrable_sq]
      linarith only [h.diag x,h.diag y]
  obtain ⟨S,w,hw,ht⟩ := exists_samples hj
  have hs (n) : HasGaussianLaw (sample (S n) (w n)) γ := (hg.smul (w n)).hasGaussianLaw_fun_sum
  have h₀ (n) : ∫ ζ, sample (S n) (w n) ζ ∂γ = 0 := by
    unfold sample
    rw [integral_finsetSum _ (fun x _ => (hg.hasGaussianLaw_eval x).integrable.const_mul _)]
    exact sum_eq_zero fun x _ => by rw [integral_const_mul,hz,mul_zero]
  let V := fun φ => t * p (points I φ)
  have hv : MemLp V 2 γ := ((hg.hasGaussianLaw I).map_fun p).memLp_two.const_mul t
  have hm : Measurable V := (p.continuous.measurable.comp (points_meas I)).const_mul t
  have hV : ∫ φ, V φ ∂γ = 0 := by
    unfold V; rw [integral_const_mul,mean_points h,mul_zero]
  refine (limit_gaussian (Y := fun n => sample (S n) (w n) + V)
    (B := 2*(c*(mass j)^2)+2*Var[V;γ])
    (fun n => (Finset.measurable_sum _ fun _ _ => (ev_meas_at _).const_mul _).add hm)
    (fun n => sample_joint hg _ _ I p t) ?_ ?_ (fun φ => (ht φ).add_const _)).imp_right (fun hv => hv.1)
  · intro n
    simp only [Pi.add_apply,integral_add (hs n).integrable (hv.integrable (by norm_num)),h₀,hV,add_zero]
  intro n
  refine (variance_double (hs n).memLp_two hv).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) le_rfl)
  refine le_trans (b := c * (∑ x ∈ S n, |w n x|)^2) ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (hw n) _) hc)
  have hmul (x y : E3) : Integrable (fun ζ : Sm =>
      w n x * (ζ : E3 → ℝ) x * (w n y * (ζ : E3 → ℝ) y)) γ :=
    ((hi x).const_mul _).integrable_mul ((hi y).const_mul _)
  rw [variance_eq_integral (hs n).aemeasurable,h₀]
  simp only [sub_zero,sample,pow_two,sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hmul x y)]
  refine sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hmul x y)]
  refine sum_le_sum fun y _ => ?_
  simp_rw [mul_mul_mul_comm (w n x) _ (w n y),integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)

theorem source : HasGaussianLaw (smearSource j) γ ∧ ∫ ζ, smearSource j ζ ∂γ = 0 := by
  simpa [show (fun _ : Sm => (0:ℝ)) = (0:Sm → ℝ) from rfl] using h.joint hj ∅ 0 0

lemma moment (x : E3) :
    (∫ ζ, (ζ:E3 → ℝ) x * smearSource j ζ ∂γ) =
      ∫ y, j y * ∫ ζ, (ζ:E3 → ℝ) y * (ζ:E3 → ℝ) x ∂γ := by
  have hb : Ward1.UM γ (fun ζ z => (ζ : E3 → ℝ) z) :=
    Ward1.UM.gauss joint_meas h.gauss.hasGaussianLaw_eval h.mean h.diag
  have ha : Ward1.UM γ (fun ζ _ => (ζ : E3 → ℝ) x) :=
    Ward1.UM.gauss ((ev_meas_at x).comp measurable_fst)
      (fun _ => h.gauss.hasGaussianLaw_eval x) (fun _ => h.mean x) (fun _ => h.diag x)
  refine Eq.trans ?_ ((hb.mul ha).swap hj)
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [smearSource,← integral_const_mul,mul_comm,mul_left_comm]

lemma variance (H : Sm) (he : ∀ x, (∫ ζ, (ζ:E3 → ℝ) x * smearSource j ζ ∂γ) = (H:E3 → ℝ) x) :
    Var[smearSource j;γ] = ell j H := by
  obtain ⟨hg,hz⟩ := h.source hj
  have hb : Ward1.UM γ (fun ζ z => (ζ : E3 → ℝ) z) :=
    Ward1.UM.gauss joint_meas h.gauss.hasGaussianLaw_eval h.mean h.diag
  have ha : Ward1.UM γ (fun ζ _ => smearSource j ζ) :=
    Ward1.UM.gauss ((smearSource_measurable hj).comp measurable_fst) (fun _ => hg) (fun _ => hz)
      (c := ∫ ζ, (smearSource j ζ)^2 ∂γ) (fun _ => le_rfl)
  rw [variance_eq_integral hg.aemeasurable,hz]
  refine Eq.trans ?_ (((hb.mul ha).swap hj).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [sub_zero,pow_two]
    change smearSource j ζ * smearSource j ζ = ∫ x, j x * ((ζ : E3 → ℝ) x * smearSource j ζ)
    simp_rw [← mul_assoc]
    rw [integral_mul_const]; rfl
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [he,mul_comm])

variable {H : Sm}
  (hH : ∀ x, (∫ φ, (φ : E3 → ℝ) x * smearSource j φ ∂γ) = (H:E3 → ℝ) x)
include hH

theorem translate_points (I : Finset E3) (p : StrongDual ℝ (I → ℝ)) :
    γ.map (fun φ => p (points I (φ+H))) =
      (γ.tilted (smearSource j)).map (fun φ => p (points I φ)) := by
  have hg : HasGaussianLaw (points I) γ := h.gauss.hasGaussianLaw I
  obtain ⟨hs,hz⟩ := source h hj
  have he : (fun φ => p (points I (φ+H))) = fun φ => p (points I φ) + p (points I H) :=
    funext fun φ => map_add p (points I φ) (points I H)
  rw [he]
  refine tilt_scalar hs hz (hg.map_fun p) (p.continuous.measurable.comp (points_meas I))
    (mean_points h I p) (fun t => (joint h hj I p t).1) ?_
  let F := fun φ => smearSource j φ • points I φ
  have hi : Integrable F γ := integrable_pi_iff.mpr fun i => hs.memLp_two.integrable_mul
    (h.gauss.hasGaussianLaw_eval i).memLp_two
  have hi' : (∫ φ, F φ ∂γ) = points I H := by
    funext i
    refine ((ContinuousLinearMap.proj i : StrongDual ℝ (I → ℝ)).integral_comp_comm hi).symm.trans ?_
    change (∫ φ, smearSource j φ * (φ : E3 → ℝ) i ∂γ) = _
    simp_rw [mul_comm (smearSource j _)]
    exact hH i
  rw [← hi',← p.integral_comp_comm hi]
  simp only [F,map_smul,smul_eq_mul,mul_comm]

theorem translate :
    γ.tilted (smearSource j) = γ.map (fun φ => φ + H) := by
  have := isProbabilityMeasure_tilted (exp_one (source h hj).1 (source h hj).2).1
  let ev : Sm → E3 → ℝ := Subtype.val
  have hev : Measurable ev := measurable_subtype_coe
  let F := fun φ : Sm => φ + H
  have hf : Measurable F := measurable_id.add_const _
  let μ := γ.tilted (smearSource j)
  let ν := γ.map F
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.aemeasurable
  have he : μ.map ev = ν.map ev := by
    apply IsProjectiveLimit.unique (P := fun I => (μ.map ev).map I.restrict) (fun I => rfl)
    intro I
    have hI : Measurable (I.restrict : (E3 → ℝ) → I → ℝ) :=
      measurable_pi_lambda _ fun _ => measurable_pi_apply _
    change (ν.map ev).map I.restrict = (μ.map ev).map I.restrict
    rw [Measure.map_map hI hev,Measure.map_map hI hev]
    change ν.map (points I) = μ.map (points I)
    have hν := Measure.isProbabilityMeasure_map (μ := ν) (points_meas I).aemeasurable
    have hμ := Measure.isProbabilityMeasure_map (μ := μ) (points_meas I).aemeasurable
    refine Measure.ext_of_charFunDual (funext fun p => ?_)
    rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
      Measure.map_map p.continuous.measurable (points_meas I),
      Measure.map_map p.continuous.measurable (points_meas I)]
    unfold ν
    rw [Measure.map_map (p.continuous.measurable.comp (points_meas I)) hf]
    exact congrArg (fun τ => charFun τ 1) (translate_points h hj hH I p)
  change μ = ν
  ext S hS
  obtain ⟨B,hB,rfl⟩ := hS
  rw [← Measure.map_apply hev hB,he,Measure.map_apply hev hB]

end Centered
end
end ConformalPhi4.Flow.FC.UV.Marked
