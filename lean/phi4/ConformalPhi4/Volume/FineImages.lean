import ConformalPhi4.Volume.FineBand

/-! Shift covariance in the fine band, retaining all its periodic images. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm}

theorem convolution_wrap (A : D.Dynamics P ε) (ha : 0 < a) (hf : HasCompactSupport f)
    (hs : Limit.IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f H)
    (hh : CompactPath H) [NeZero a] (x : E3) :
    (∫ y, (f ∘ euclid) y * ∑' z : Grid, fineBand A n (x-y+move a z)) =
      (wrap a hh:E3 → ℝ) x := by
  have hj := test_bc hf
  obtain ⟨b,hb⟩ := hj.supp
  have hap : (0:ℝ) < a := by exact_mod_cast ha
  obtain ⟨r,hr⟩ := exists_nat_gt ((1+‖x‖+b)/(a:ℝ))
  let S := box 0 r
  have he (z : Grid) (hz : z ∉ S) (y : E3) :
      (f ∘ euclid) y * fineBand A n (x-y+move a z) = 0 := by
    by_cases h : b < ‖y‖
    · rw [hb y h,zero_mul]
    by_cases hw : 1 ≤ ‖x-y+move a z‖
    · rw [fine_support A n _ hw,mul_zero]
    have hm : ‖move a z‖ ≤ 1+‖x‖+b := by
      have ht := norm_sub_le (x-y+move a z) (x-y)
      rw [add_sub_cancel_left] at ht
      linarith [norm_sub_le x y]
    exfalso; apply hz; refine mem_box.mpr fun i => ?_
    have hu : ‖(a:ℝ)*(z i:ℝ)‖ ≤ 1+‖x‖+b := (norm_le_pi_norm (move a z) i).trans hm
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hap,mul_comm,← le_div_iff₀ hap] at hu
    rw [Pi.zero_apply,sub_zero]; exact_mod_cast (hu.trans_lt hr).le
  have h₁ (y) : (f ∘ euclid) y * ∑' z : Grid, fineBand A n (x-y+move a z) =
      ∑ z ∈ S, (f ∘ euclid) y * fineBand A n (x-y+move a z) := by
    rw [← tsum_mul_left]; exact tsum_eq_sum fun z hz => he z hz y
  have h₂ (z : Grid) : (H:E3 → ℝ) (x+move a z) =
      ∫ y, (f ∘ euclid) y * fineBand A n (x-y+move a z) := by
    rw [shift_value A hs]
    simp_rw [add_sub_right_comm x (move a z)]
  change _ = ∑' z : Grid, (H:E3 → ℝ) (x + move a z)
  simp_rw [h₁,h₂]
  erw [integral_finsetSum S (fun z _ => (hj.mul_cont ((fine_cont A n).comp
    (show Continuous (fun y => x-y+move a z) by fun_prop))).integrable)]
  symm; apply tsum_eq_sum; intro z hz; simp_rw [he z hz]; simp

lemma band_um (hL : 1 ≤ P.L) (h : D.Gaussian (scalingDimension ε) P.L n q γ) :
    Ward1.UM γ fun ζ x => (ζ : E3 → ℝ) x := by
  have := h.1
  exact Ward1.UM.gauss joint_meas (fun x => h.2.1.hasGaussianLaw_eval (euclid x))
    (fun x => h.2.2.1 (euclid x)) (fun y => (diagonal hL h y).le)

lemma smear_cov {j : E3 → ℝ} (hL : 1 ≤ P.L) (h : D.Gaussian (scalingDimension ε) P.L n q γ)
    (hj : Ward1.BC j) (x : E3) :
    (∫ ζ, (ζ:E3 → ℝ) x * smearSource j ζ ∂γ) =
      ∫ y, j y * ∫ ζ, (ζ:E3 → ℝ) x * (ζ:E3 → ℝ) y ∂γ := by
  have := h.1
  have ha : Ward1.UM γ (fun ζ _ => (ζ : E3 → ℝ) x) :=
    Ward1.UM.gauss ((ev_meas_at x).comp measurable_fst)
      (fun _ => h.2.1.hasGaussianLaw_eval (euclid x)) (fun _ => h.2.2.1 (euclid x))
      (c := ∫ ζ, ((ζ : E3 → ℝ) x)^2 ∂γ) (fun _ => le_rfl)
  refine Eq.trans ?_ ((ha.mul (band_um hL h)).swap hj)
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [smearSource,← integral_const_mul,mul_left_comm]

lemma smear_variance {j : E3 → ℝ} (hL : 1 ≤ P.L)
    (h : D.Gaussian (scalingDimension ε) P.L n q γ) (hj : Ward1.BC j) :
    Var[smearSource j;γ] = ∫ x, j x * ∫ ζ, (ζ:E3 → ℝ) x * smearSource j ζ ∂γ := by
  have := h.1
  obtain ⟨hg,hz,_⟩ := smear_gaussian hL h hj
  have ha : Ward1.UM γ (fun ζ _ => smearSource j ζ) :=
    Ward1.UM.gauss ((smearSource_measurable hj).comp measurable_fst) (fun _ => hg) (fun _ => hz)
      (c := ∫ ζ, (smearSource j ζ)^2 ∂γ) (fun _ => le_rfl)
  rw [variance_eq_integral hg.aemeasurable,hz]
  refine Eq.trans ?_ (((band_um hL h).mul ha).swap hj)
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [sub_zero,pow_two]
  change smearSource j ζ * smearSource j ζ = ∫ x, j x * ((ζ : E3 → ℝ) x * smearSource j ζ)
  simp_rw [← mul_assoc]
  rw [integral_mul_const]; rfl

end
end ConformalPhi4.Volume
