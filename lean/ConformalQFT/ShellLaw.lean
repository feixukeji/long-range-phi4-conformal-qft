import ConformalQFT.ShellExtension
import ConformalPhi4.TheoremDNoise
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Smooth whole-space realizations of the limiting bands. The two real
Fourier modes use the square root of the spectral density only in the
Hilbert space of the noise. -/
namespace ConformalQFT.Lattice.Shell
open MeasureTheory ProbabilityTheory Set ConformalPhi4 Flow Flow.FC
open scoped ContDiff InnerProductSpace Real SchwartzMap
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

namespace Spectral

abbrev H := Lp ℝ 2 (volume : Measure R3)
abbrev G := PiLp 2 (fun _ : Fin 2 => H)

def form (p : R3) : E3 →L[ℝ] ℝ :=
  (innerSL ℝ p).comp DCutoff.euclid.toContinuousLinearMap

lemma form_apply (p : R3) (x : E3) : form p x = ⟪p,DCutoff.euclid x⟫_ℝ := rfl

lemma form_axis (p : R3) (i : Fin 3) : form p (Pi.single i 1) = p i := by
  have h : DCutoff.euclid (Pi.single i 1) = EuclideanSpace.single i (1:ℝ) := by
    ext j
    simp [DCutoff.euclid]
  rw [form_apply,h,EuclideanSpace.inner_single_right]
  simp

def amplitude (w : R3 → ℝ) (p : R3) := Real.sqrt (w p / (2*π)^3)

def mode (w : R3 → ℝ) (b : ℝ) (p : R3) : Sm :=
  ⟨fun x => amplitude w p * Real.cos (form p x + b),by
    change ContDiff ℝ ∞ (fun x => amplitude w p * Real.cos (form p x + b))
    fun_prop⟩

def coeff (p : R3) (w : R3 → ℝ) (l : List (Fin 3)) :=
  amplitude w p * (l.map (fun i => p i)).prod

lemma mode_pw (w : R3 → ℝ) (b : ℝ) (p : R3) (l : List (Fin 3)) :
    (pw l (mode w b p) : E3 → ℝ) = fun x =>
      coeff p w l * Real.cos (form p x + (b+l.length*(π/2))) := by
  induction l with
  | nil =>
    funext x
    simp only [pw_nil,coeff,List.map_nil,List.prod_nil,mul_one,List.length_nil,Nat.cast_zero,
      zero_mul,add_zero]
    rfl
  | cons i l ih =>
    funext x
    have hd := (((form p).hasFDerivAt (x := x)).add_const (b+l.length*(π/2))).cos.const_mul
      (coeff p w l)
    rw [pw_cons,pd_apply,ih,hd.fderiv]
    simp only [smul_apply,smul_eq_mul,form_axis,coeff,List.map_cons,
      List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show form p x + (b+((l.length:ℝ)+1)*(π/2)) =
      form p x + (b+l.length*(π/2)) + π/2 by ring,Real.cos_add_pi_div_two]
    ring

variable {w : R3 → ℝ} (hw : Measurable w) (hp : ∀ p, 0 ≤ w p)
    (hi : ∀ j : ℕ, Integrable (fun p => |w p| * ‖p‖^j))

include hw hp hi in
lemma dominated (b : ℝ) :
    Dm volume (mode w b) (fun l p => amplitude w p * ‖p‖^l.length) := by
  have hm : Measurable (amplitude w) := by unfold amplitude; fun_prop
  constructor
  · intro l x
    simp only [mode_pw,form_apply,coeff]
    have hl (a : List (Fin 3)) : Measurable (fun p : R3 => (a.map (fun i => p i)).prod) := by
      induction a with
      | nil => simp
      | cons i a ih => simp only [List.map_cons,List.prod_cons]; fun_prop
    exact (hm.mul (hl l)).mul (by fun_prop)
  · intro l
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine ((hi (l.length*2)).div_const ((2*π)^3)).congr (ae_of_all _ fun p => ?_)
    change |w p| * ‖p‖^(l.length*2) / (2*π)^3 = (amplitude w p * ‖p‖^l.length)^2
    rw [abs_of_nonneg (hp p),mul_pow (amplitude w p),← pow_mul,amplitude,Real.sq_sqrt
      (div_nonneg (hp p) (by positivity)),div_mul_eq_mul_div]
  · intro l p x
    have ha : 0 ≤ amplitude w p := Real.sqrt_nonneg _
    have hl (a : List (Fin 3)) :
        |(a.map (fun i => p i)).prod| ≤ ‖p‖^a.length := by
      induction a with
      | nil => simp
      | cons i a ih =>
        rw [List.map_cons,List.prod_cons,abs_mul,List.length_cons,pow_succ']
        exact mul_le_mul (PiLp.norm_apply_le p i) ih (abs_nonneg _) (norm_nonneg _)
    rw [mode_pw,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
    rw [coeff,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hl l) ha

def vector (hw : Measurable w) (hp : ∀ p, 0 ≤ w p)
    (hi : ∀ j : ℕ, Integrable (fun p => |w p| * ‖p‖^j)) (x : E3) : G :=
  WithLp.toLp 2 (fun i => (dominated hw hp hi (if i = 0 then 0 else -(π/2))).L [] x)

include hw hp hi

lemma vector_smooth : ContDiff ℝ ∞ (vector hw hp hi) := by
  rw [contDiff_piLp]
  intro i
  exact contDiff_infty.mpr fun n => (dominated hw hp hi
    (if i = 0 then 0 else -(π/2))).contDiff_n n []

lemma vector_pair (x y : E3) :
    ⟪vector hw hp hi x,vector hw hp hi y⟫_ℝ = angular w (DCutoff.euclid (x-y)) := by
  let v (b : ℝ) := (dominated hw hp hi b).L []
  have he : ⟪vector hw hp hi x,vector hw hp hi y⟫_ℝ =
      ⟪v 0 x,v 0 y⟫_ℝ + ⟪v (-(π/2)) x,v (-(π/2)) y⟫_ℝ := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,vector,v]
  have hh (b : ℝ) : Integrable (fun p => ⟪v b x p,v b y p⟫_ℝ) :=
    L2.integrable_inner (v b x) (v b y)
  rw [he,L2.inner_def,L2.inner_def,← integral_add (hh _) (hh _),angular,← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [(dominated hw hp hi 0).L_ae [] x,(dominated hw hp hi 0).L_ae [] y,
    (dominated hw hp hi (-(π/2))).L_ae [] x,(dominated hw hp hi (-(π/2))).L_ae [] y]
    with p h₁ h₂ h₃ h₄
  simp only [v,h₁,h₂,h₃,h₄,pw_nil,mode,Real.inner_apply,form_apply,add_zero,← sub_eq_add_neg,
    map_sub,inner_sub_right,Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
  have ha : amplitude w p ^ 2 = w p / (2*π)^3 := Real.sq_sqrt (div_nonneg (hp p) (by positivity))
  rw [mul_div_right_comm,← ha]
  ring

end Spectral

def Gaussian (Γ : R3 → ℝ) (P : Measure Sm) :=
  IsProbabilityMeasure P ∧ IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x) P ∧
  (∀ x, ∫ φ, (φ : E3 → ℝ) x ∂P = 0) ∧
  ∀ x y, ∫ φ, (φ : E3 → ℝ) x * (φ : E3 → ℝ) y ∂P = Γ (DCutoff.euclid (x-y))

theorem angular_law {w : R3 → ℝ} (hw : Measurable w) (hp : ∀ p, 0 ≤ w p)
    (hi : ∀ j : ℕ, Integrable (fun p => |w p| * ‖p‖^j)) :
    ∃ P : Measure Sm, Gaussian (angular w) P := by
  let : SecondCountableTopology Spectral.H := Lp.SecondCountableTopology
  obtain ⟨P,hP,hg,hz,hc⟩ := White.exists_law (Spectral.vector_smooth hw hp hi)
  exact ⟨P,hP,hg,hz,fun x y => (hc x y).trans (Spectral.vector_pair hw hp hi x y)⟩

theorem limit_law (F : 𝓢(ℝ,ℝ)) {s : ℝ} (hs : s ∈ Icc (3/4:ℝ) (4/5)) {A : Set ℝ}
    (hA : A ⊆ Ioi 1) :
    ∃ P : Measure Sm, Gaussian (limitKernel F s A) P := by
  refine angular_law (measurable_mixture s (measurable_target F s) A) (fun p => ?_)
    (fun j => ((target_estimate F j).choose_spec.2 _ hs A hA).2.1)
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hA (ae_restrict_mem measurableSet_Ioi)]
    with r hr
  exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_of_lt hr)) _)
    (profile_nonneg (s := s) ⟨by linarith [hs.1],by linarith [hs.2]⟩ F _)

end
end ConformalQFT.Lattice.Shell
