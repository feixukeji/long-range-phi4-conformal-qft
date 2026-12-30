import ConformalPhi4.WardOddCell
import ConformalPhi4.WardProbeMean

/-! The Jacobian for the insertion is kept separate from the two
source factors in the covariance. -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (BC Gf Jf KK XX V1 v1)
set_option maxHeartbeats 1500000
variable {D : DCutoff} {Δ g μ c : ℝ} {L m q M : ℕ}
  {C : Sm} {j χ : E3 → ℝ} {γ : Measure Sm} {f : Test}
variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N}
  {ε : ℝ} {A : D.Dynamics P ε} {B C' : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C' B}
open Dynamics BMS
local notation "dε" => scalingDimension ε
open Dynamics.Initial (probeMean)

variable (A) (n : ℕ)
def sourceAtProbe (A : D.Dynamics P ε) (n : ℕ) (f : Test) :=
  openCov D (scalingDimension ε) ((P.L:ℝ)^(n+1))⁻¹ (bareSource ((P.L:ℝ)^n) (scalingDimension ε) f)

include A in
lemma ibp_kernel (x : R3) :
    D.P dε ((P.L:ℝ)^(n+1))⁻¹ 1 (((P.L:ℝ)^n) • x) =
      ((P.L:ℝ)^n) ^ (-(2*dε)) * D.P dε (P.L:ℝ)⁻¹ ((P.L:ℝ)^n) x := by
  have hp := zero_lt_one.trans P.L1
  have ht := pow_pos hp n
  have h := Cov141.PU_scale (p := 2*dε) (u := D.u) ht
    (inv_nonneg.mpr hp.le) (Initial.full_slice P n) (((P.L:ℝ)^n) • x)
  rw [inv_smul_smul₀ ht.ne',div_self ht.ne',
    show (P.L:ℝ)⁻¹ / ((P.L:ℝ)^n) = ((P.L:ℝ)^(n+1))⁻¹ by rw [pow_succ,mul_inv,div_eq_mul_inv,mul_comm]] at h
  exact h.symm

lemma sourceAtProbe_eq (f : Test) (x : R3) :
    sourceAtProbe A n f (barePoint ((P.L:ℝ)^n) x) = ((P.L:ℝ)^n) ^ (-dε) * probeMean A f n x := by
  have hp := pow_pos (zero_lt_one.trans P.L1) n
  rw [sourceAtProbe,openCov,bare_integral hp,probeMean,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have he : euclid (barePoint ((P.L:ℝ)^n) x - barePoint ((P.L:ℝ)^n) y) = ((P.L:ℝ)^n) • (x-y) := by
    rw [map_sub,barePoint,barePoint,map_smul,map_smul,← smul_sub]; rfl
  rw [he,bare_source_point hp,ibp_kernel A]
  have hs : ((P.L:ℝ)^n) ^ 3 * ((P.L:ℝ)^n) ^ (dε-3) * ((P.L:ℝ)^n) ^ (-(2*dε)) = ((P.L:ℝ)^n) ^ (-dε) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hp,← Real.rpow_add hp]
    push_cast
    ring_nf
  rw [← hs]; ring

lemma source_pair_eq (f : Test) :
    (∫ x, bareSource ((P.L:ℝ)^n) dε f x * sourceAtProbe A n f x) = variance D dε P.L n 1 f := by
  have hp := pow_pos (zero_lt_one.trans P.L1) n
  rw [bare_integral hp,← integral_const_mul,variance,pow_one]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [bare_source_point hp,sourceAtProbe_eq]
  have hs : ((P.L:ℝ)^n) ^ 3 * ((P.L:ℝ)^n) ^ (dε-3) * ((P.L:ℝ)^n) ^ (-dε) = 1 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hp,← Real.rpow_add hp]
    push_cast; ring_nf; simp
  change _ = f x * probeMean A f n x
  linear_combination (f x * probeMean A f n x) * hs

lemma source_cross_eq (f : Test) (V : E3 → ℝ) :
    (∫ x, sourceAtProbe A n f x * V x) = ((P.L:ℝ) ^ (3-dε)) ^ n *
      ∫ x, probeMean A f n x * V (barePoint ((P.L:ℝ)^n) x) := by
  have hp := zero_lt_one.trans P.L1
  have hn := pow_pos hp n
  rw [bare_integral hn,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [sourceAtProbe_eq]
  have he : ((P.L:ℝ)^n) ^ 3 * ((P.L:ℝ)^n) ^ (-dε) = ((P.L:ℝ) ^ (3-dε)) ^ n := by
    rw [← Real.rpow_natCast,← Real.rpow_add hn,← Real.rpow_natCast_mul hp.le,
      ← Real.rpow_mul_natCast hp.le]
    push_cast; ring_nf
  rw [← he]; ring

end
end ConformalPhi4.Limit
