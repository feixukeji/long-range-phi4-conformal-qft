import ConformalPhi4.Volume.ShiftLimit
import ConformalPhi4.Volume.TiltField

/-! The rescaled first n layers and the remaining m layers add to the
variance in the cutoff identity. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm}

def fineBand (_A : D.Dynamics P ε) (n : ℕ) (x : E3) :=
  D.P (scalingDimension ε) 1 ((P.L:ℝ)^n) (euclid x)

lemma fine_scale (A : D.Dynamics P ε) (n : ℕ) (x : E3) :
    fineBand A n x = (((P.L:ℝ)^n)^(scalingDimension ε))^2 * band A n ((P.L:ℝ)^n • x) := by
  unfold band fineBand
  simpa only [Nat.add_zero,pow_zero,inv_one,map_smul] using
    (rescale_P D (scalingDimension ε) P.odd.pos n 0 (euclid x)).symm

lemma fine_cont (A : D.Dynamics P ε) (n : ℕ) : Continuous (fineBand A n) := by
  simp_rw [show fineBand A n = _ from funext (fine_scale A n)]
  exact continuous_const.mul ((band_bound A n).1.comp (show Continuous (fun x : E3 => (P.L:ℝ)^n • x) by fun_prop))

lemma fine_support_euclid (A : D.Dynamics P ε) (n : ℕ) (x : E3) (hy : 1 ≤ ‖euclid x‖) : fineBand A n x = 0 := by
  have hl := one_le_pow₀ P.L1.le (n := n)
  rw [fineBand,DCutoff.P,Cov141.PU,intervalIntegral.integral_of_le hl]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change t^(2*scalingDimension ε-1) * D.u (t • euclid x) = 0
  rw [D.u_support _ ?_,mul_zero]
  rw [norm_smul,Real.norm_of_nonneg (by linarith [ht.1])]
  exact one_le_mul_of_one_le_of_one_le ht.1.le hy

lemma fine_support (A : D.Dynamics P ε) (n : ℕ) (x : E3) (hx : 1 ≤ ‖x‖) : fineBand A n x = 0 :=
  fine_support_euclid A n x (hx.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => PiLp.norm_apply_le (euclid x) i))

lemma test_bc (hf : HasCompactSupport f) : Ward1.BC (f ∘ euclid) :=
  Ward1.BC.ofCont (f.continuous.comp euclid.continuous)
    (hf.comp_homeomorph euclid.toHomeomorph)

lemma located_test (hf : HasCompactSupport f) (hb : Limit.Encloses B f) :
    Located B (f ∘ euclid) :=
  ⟨test_bc hf,fun x hx => hb x ⟨euclid x,subset_tsupport f hx,by simp⟩⟩

lemma shift_value (A : D.Dynamics P ε) (hs : Limit.IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f H)
    (x : E3) : (H:E3 → ℝ) x = ∫ y, (f ∘ euclid) y * fineBand A n (x-y) := by
  rw [hs,← int_R3]
  simp only [Function.comp_apply,fineBand,map_sub]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

lemma confined_shift (A : D.Dynamics P ε) (hb : Limit.Encloses B f)
    (hs : Limit.IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f H) : Confined B H := by
  intro x hx
  apply hb
  by_contra hn
  apply hx
  rw [shift_value A hs]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  by_cases hy : f (euclid y) = 0
  · exact mul_eq_zero_of_left hy _
  have hz : 1 ≤ ‖euclid (x-y)‖ := le_of_not_gt fun he =>
    hn ⟨euclid y,subset_tsupport f hy,by rw [dist_eq_norm,← map_sub]; exact he.le⟩
  exact mul_eq_zero_of_right _ (fine_support_euclid A n _ hz)

theorem variance_split (A : D.Dynamics P ε) (n l : ℕ) (hf : HasCompactSupport f) :
    Limit.variance D (scalingDimension ε) P.L n l f =
      quadratic (f ∘ euclid) (fineBand A n) + quadratic (f ∘ euclid) (band A l) := by
  have hd : 1 ≤ 2*scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hb (x) : |fineBand A n x| ≤ |(((P.L:ℝ)^n)^(scalingDimension ε))^2| * D.supD [] := by
    rw [fine_scale,abs_mul]; exact mul_le_mul_of_nonneg_left ((band_bound A n).2 _) (abs_nonneg _)
  rw [← quadratic_add (test_bc hf) (fine_cont A n) (band_bound A l).1 hb (band_bound A l).2]
  have he (x) : (fineBand A n + band A l) x =
      D.P (scalingDimension ε) ((P.L:ℝ)^l)⁻¹ ((P.L:ℝ)^n) (euclid x) := by
    rw [Pi.add_apply,add_comm]
    exact Cov141.PU_add hd D.u_cont _ _ _ _
  rw [Limit.variance,quadratic,← int_R3]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg (f x * ·) ?_)
  rw [← int_R3]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [he,map_sub]; exact mul_comm _ _

end
end ConformalPhi4.Volume
