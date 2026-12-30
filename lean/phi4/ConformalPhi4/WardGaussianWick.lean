import ConformalPhi4.WardGaussianTilt
import ConformalPhi4.WardInitialReg
import ConformalPhi4.Abstract.Calibration

/-! The three Gaussian calibration polynomials, including the
subtraction of the quartic constant. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace ConformalPhi4.BMS.FluctuationLaw
open Flow Flow.FC Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {K₁ ε : ℝ} {σ L : ℕ} {D : CovarianceData K₁ σ L ε} (M : FluctuationLaw D)
  {j : E3 → ℝ} (hj : Ward1.BC j)
open Wick

include hj in
theorem tilted_eval (x : E3) (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ ζ, Source.factor M.P (smearSource j) 1 ζ * F ((ζ : E3 → ℝ) x) ∂M.P) =
      ∫ ζ : Sm, F ((ζ : E3 → ℝ) x + meanShift D j x) ∂M.P := by
  have := M.probability
  let Y := fun ζ : Sm => (ζ : E3 → ℝ) x
  have h : (∫ ζ, F (Y ζ) ∂(M.P.tilted (smearSource j))) =
      ∫ ζ : Sm, F ((ζ : E3 → ℝ) x + meanShift D j x) ∂M.P := by
    rw [← integral_map (ev_meas_at x).aemeasurable hF.aestronglyMeasurable,
      M.tilted_point hj x,integral_map ((ev_meas_at x).add_const _).aemeasurable hF.aestronglyMeasurable]
  rw [integral_tilted] at h
  obtain ⟨hX,h₀,_⟩ := M.smearSource_gaussian hj
  have H := centered_mgf hX h₀ 1
  simp only [mgf,one_mul,one_pow,mul_one] at H
  simp only [H,smul_eq_mul,Y] at h
  simpa only [Source.factor,one_mul,one_pow,mul_one,Real.exp_sub] using h

include hj in
theorem tilted_wick (x : E3) (p : Power) (a : ℝ) :
    let Y := fun ζ : Sm => p.poly ((D.C : E3 → ℝ) 0) ((ζ : E3 → ℝ) x + a)
    (∫ ζ, Source.factor M.P (smearSource j) 1 ζ * Y ζ ∂M.P) =
      p.poly (ctAt L ε D.cov) (meanShift D j x + a) := by
  intro Y
  let F := fun t => p.poly ((D.C : E3 → ℝ) 0) (t+a)
  have hm : Measurable F := by
    cases p <;> simp only [F,Power.poly,wick2,wick4] <;> fun_prop
  exact (M.tilted_eval hj x F hm).trans ((integral_congr_ae
    (Eventually.of_forall fun ζ => congrArg (p.poly _) (add_assoc _ _ _))).trans
      (Wick.mean M x p (meanShift D j x+a)).2)

end
end ConformalPhi4.BMS.FluctuationLaw

namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open BMS BMS.Wick BMS.FluctuationLaw
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  (A : D.Dynamics P ε)

def probeMean (A : D.Dynamics P ε) (f : Test) (n : ℕ) (x : R3) :=
  ∫ y, D.P (scalingDimension ε) (P.L:ℝ)⁻¹ ((P.L:ℝ)^n) (x-y) * f y

def missing (A : D.Dynamics P ε) :=
  (P.L:ℝ)^(-(2*scalingDimension ε)) * D.P (scalingDimension ε) 0 1 0

theorem mean_shift (f : Test) (n : ℕ) (x : E3) :
    meanShift A.J.D (f ∘ euclid) x + (offset A n f : E3 → ℝ) x =
      probeMean A f n (euclid x) := by
  have hp := inv_pos.mpr (zero_lt_one.trans P.L1)
  have hh := inv_le_one_of_one_le₀ P.L1.le
  have h : meanShift A.J.D (f ∘ euclid) x =
      (smear D (dim_lower A) hp hh f : E3 → ℝ) x := by
    rw [meanShift,smear,cvl_apply' (slice_compact D _ _ _),A.gamma]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [slice_eq,Function.comp_apply,raw]; exact mul_comm _ _)
  rw [h]
  have he := smear_add D (dim_lower A) hp hh (one_le_pow₀ P.L1.le (n := n)) f
  exact (congrArg (fun u : Sm => (u : E3 → ℝ) x) he).trans
    (smear_eq D (dim_lower A) hp _ f x)

lemma missing_eq : ctAt P.L ε A.J.D.cov = missing A := by
  change (P.L:ℝ)^(-(2*scalingDimension ε)) * (A.J.D.Cp : E3 → ℝ) 0 = _
  rw [A.next,A.wick]; rfl

def column : Power → Abstract.Column
  | .linear => .odd
  | .square => .quadratic
  | .fourth => .quartic

lemma gaussian_subtract (p : Power) (δ t : ℝ) :
    p.poly δ t - p.poly δ 0 = (column p).gaussian δ t := by
  cases p <;> simp [Power.poly,wick2,wick4,column,Abstract.Column.gaussian] <;> ring

theorem gaussian_response (f : Test) (hf : HasCompactSupport f) (n : ℕ) (x : E3) (p : Power) :
    let Y := fun (a : ℝ) (ζ : Sm) => p.poly ((A.J.D.C : E3 → ℝ) 0) ((ζ : E3 → ℝ) x + a)
    let Z := Source.factor A.J.M.P (smearSource (f ∘ euclid)) 1
    (∫ ζ, Z ζ * Y ((offset A n f : E3 → ℝ) x) ζ ∂A.J.M.P) -
      (∫ ζ, Y 0 ζ ∂A.J.M.P) =
        (column p).gaussian (missing A) (probeMean A f n (euclid x)) := by
  have hj : Ward1.BC (f ∘ euclid) := Ward1.BC.ofCont (sm_cont (raw f)) (raw_compact hf)
  intro Y Z
  exact (congrArg₂ (· - ·) (A.J.M.tilted_wick hj x p ((offset A n f : E3 → ℝ) x))
    (Wick.mean A.J.M x p 0).2).trans (by rw [mean_shift,← missing_eq A]; exact gaussian_subtract _ _ _)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
