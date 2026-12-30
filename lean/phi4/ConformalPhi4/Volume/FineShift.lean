import ConformalPhi4.Volume.FineImages

/-! On the fine Gaussian, the Cameron-Martin vector is precisely
the rescaling of the periodic sum of H. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm}

def shrink (_A : D.Dynamics P ε) (n : ℕ) : Module.End ℝ Sm :=
  scl (((P.L:ℝ)^n)^(-scalingDimension ε)) ((P.L:ℝ)^n)⁻¹

def frontSource (_A : D.Dynamics P ε) (n : ℕ) (f : Limit.Test) :=
  bareSource ((P.L:ℝ)^n) (scalingDimension ε) f

lemma scale_pos (_A : D.Dynamics P ε) (n : ℕ) : 0 < (P.L:ℝ)^n :=
  pow_pos (zero_lt_one.trans P.L1) _

lemma front_bc (A : D.Dynamics P ε) (n : ℕ) (hf : HasCompactSupport f) :
    Ward1.BC (frontSource A n f) := bareSource_BC (scale_pos A n) _ hf

lemma push_front (A : D.Dynamics P ε) (n : ℕ) (f : Limit.Test) (F : E3 → ℝ) :
    (∫ x, frontSource A n f x * F x) =
      ((P.L:ℝ)^n)^(scalingDimension ε) * ∫ x, (f ∘ euclid) x * F ((P.L:ℝ)^n • x) := by
  have hp := scale_pos A n
  rw [frontSource,bareSource,push_source (inv_pos.mpr hp),Real.inv_rpow hp.le,
    Real.rpow_neg hp.le,inv_inv,inv_inv]

variable [NeZero a] (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (h : D.Gaussian (scalingDimension ε) P.L n (a-3) γ)
    (hf : HasCompactSupport f) (hs : Limit.IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f H)
    (hh : CompactPath H)
include ha h hf hs hh

lemma fine_cov_scaled (x : E3) :
    ((P.L:ℝ)^n)^(scalingDimension ε) *
      (∫ ζ, (ζ:E3 → ℝ) ((P.L:ℝ)^n • x) * smearSource (frontSource A n f) ζ ∂γ) =
      (wrap a hh:E3 → ℝ) x := by
  let L := (P.L:ℝ)^n
  let Δ := scalingDimension ε
  have ht (y : E3) :
      (∫ ζ, (L^Δ * (ζ:E3 → ℝ) (L • x)) * (L^Δ * (ζ:E3 → ℝ) (L • y)) ∂γ) =
        ∑' z : Grid, fineBand A n (x-y+move a z) := by
    have hz := Gaussian.rescaled_covariance (N := n) (m := 0) h P.odd.pos (euclid x) (euclid y)
    simp only [DCutoff.side,pow_zero,inv_one,mul_one,← map_smul,Nat.cast_sub ha,Nat.cast_ofNat,
      sub_add_cancel] at hz
    exact hz
  rw [← convolution_wrap A (by omega) hf hs hh,smear_cov P.odd.pos h (front_bc A n hf),
    push_front A n f (fun x' => ∫ ζ, (ζ:E3 → ℝ) ((P.L:ℝ)^n • x) * (ζ:E3 → ℝ) x' ∂γ),
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← ht y]
  simp_rw [mul_mul_mul_comm (L^Δ) _ (L^Δ),integral_const_mul]
  unfold L Δ; ring

theorem fine_cov (x : E3) :
    (∫ ζ, (ζ:E3 → ℝ) x * smearSource (frontSource A n f) ζ ∂γ) =
      (shrink A n (wrap a hh):E3 → ℝ) x := by
  have hp := scale_pos A n
  have ht := fine_cov_scaled A ha h hf hs hh (((P.L:ℝ)^n)⁻¹ • x)
  rw [smul_inv_smul₀ hp.ne'] at ht
  rw [shrink,scl_apply,← ht,Real.rpow_neg hp.le,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hp _).ne']

theorem front_variance :
    Var[smearSource (frontSource A n f);γ] = ∫ x, (f ∘ euclid) x * (wrap a hh:E3 → ℝ) x := by
  rw [smear_variance P.odd.pos h (front_bc A n hf),
    push_front A n f (fun x => ∫ ζ, (ζ:E3 → ℝ) x * smearSource (frontSource A n f) ζ ∂γ),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [mul_left_comm,fine_cov_scaled A ha h hf hs hh]

omit [NeZero a] ha h in
theorem fine_variance :
    ∀ᶠ a : ℕ in atTop, ∀ γ, D.Gaussian (scalingDimension ε) P.L n (a-3) γ →
      Var[smearSource (frontSource A n f);γ] = quadratic (f ∘ euclid) (fineBand A n) := by
  obtain ⟨b,hb⟩ := (test_bc hf).supp
  filter_upwards [wrap_range hh b,eventually_ge_atTop 3] with a hq ha γ hg
  have : NeZero a := ⟨by omega⟩
  rw [front_variance A ha hg hf hs hh,quadratic]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : b < ‖x‖
  · rw [hb x hx,zero_mul,zero_mul]
  rw [hq _ (le_of_not_gt hx),shift_value A hs]

end
end ConformalPhi4.Volume
