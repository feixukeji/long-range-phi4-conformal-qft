import ConformalQFT.BridgeBand
import ConformalQFT.TwistWrapLimit

/-! The continuous prefix in observation coordinates. Both endpoints
agree with the uncut kernel outside the unit ball. Only the initial
endpoint contributes to the difference from the limiting prefix. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped SchwartzMap Real FourierTransform
open private prefix_integrable from ConformalQFT.MeshVariance
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

namespace Shift

def kernel (ε R : ℝ) (C D : Sm) (x : R3) :=
  R^(2*dim ε) * DCutoff.eval C (R • x) - DCutoff.eval D x

def remainder (ε : ℝ) (u : R3 → ℝ) (C : Sm) (x : R3) :=
  uncut (power ε) u x - DCutoff.eval C x

lemma radius {L : ℕ} (hl : 1 < L) (n : ℕ) : 1 ≤ (L:ℝ)^n :=
  one_le_pow₀ (by exact_mod_cast hl.le)

lemma exponent (ε : ℝ) : 2*dim ε = 3-2*power ε := by unfold dim power; ring

lemma kernel_continuous (ε R : ℝ) (C D : Sm) : Continuous (kernel ε R C D) :=
  (((DCutoff.eval_cont C).comp (continuous_const_smul R)).const_mul _).sub (DCutoff.eval_cont D)

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) {L : ℕ} (hl : 1 < L)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0) {C D : Sm}
    (hc : ∀ x : R3, 1 < ‖x‖ → DCutoff.eval C x = low F (power ε) x)
    (hd : ∀ x : R3, 1 < ‖x‖ → DCutoff.eval D x = low F (power ε) x)

include he hu hz hc in
lemma remainder_zero {x : R3} (hx : 1 < ‖x‖) : remainder ε u C x = 0 := by
  rw [remainder,hc x hx]
  have hs := power_interval he
  exact prefix_support ⟨hs.1.le,hs.2⟩ hu hz (by linarith)

include he hu hz in
lemma difference {R : ℝ} (hR : 0 < R) (C D : Sm) {x : R3} (hx : x ≠ 0) :
    remainder ε u D x - kernel ε R C D x = R^(2*dim ε) * remainder ε u C (R • x) := by
  have h := uncut_dilate hu hz (power_interval he) hR hx
  rw [remainder,kernel,remainder,exponent,h]
  ring

include he hu hz hc hd in
lemma kernel_zero {R : ℝ} (hR : 1 ≤ R) {x : R3} (hx : 1 < ‖x‖) :
    kernel ε R C D x = 0 := by
  have hp := zero_lt_one.trans_le hR
  have hx' : 1 < ‖R • x‖ := by
    rw [norm_smul_of_nonneg hp.le]
    exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _) hR)
  have h := difference he hu hz hp C D (norm_pos_iff.mp (zero_lt_one.trans hx))
  rw [remainder_zero he hu hz hd hx,remainder_zero he hu hz hc hx',mul_zero,zero_sub,
    neg_eq_zero] at h
  exact h

include he hu hz hc hd in
lemma kernel_integrable {R : ℝ} (hR : 1 ≤ R) : Integrable (kernel ε R C D) := by
  apply (kernel_continuous ..).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall (0:R3) 1) fun x hx =>
    kernel_zero he hu hz hc hd hR ?_
  rwa [mem_closedBall_zero_iff,not_le] at hx

include he hu hz hc hl in
lemma remainder_integrable (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    Integrable (remainder ε u C) := by
  have hs := power_interval he
  have hv : Continuous (low F (power ε)) :=
    (Shell.limit_smooth F ⟨hs.1.le,hs.2⟩ (Subset.refl _)).continuous
  have hi : Integrable (fun x => low F (power ε) x - DCutoff.eval C x) := by
    apply (hv.sub (DCutoff.eval_cont C)).integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (isCompact_closedBall (0:R3) 1) fun x hx => ?_
    rw [mem_closedBall_zero_iff,not_le] at hx
    exact sub_eq_zero.mpr (hc x hx).symm
  refine ((prefix_integrable hB hF hn hu hz hs hl).add hi).congr (ae_of_all _ fun x => ?_)
  change uncut (power ε) u x - low F (power ε) x +
    (low F (power ε) x - DCutoff.eval C x) = _
  exact sub_add_sub_cancel ..

include he hu hz in
lemma distance {R : ℝ} (hR : 0 < R) (C D : Sm) :
    (∫ x, ‖remainder ε u D x - kernel ε R C D x‖) =
      R^(-(2*power ε)) * ∫ x, ‖remainder ε u C x‖ := by
  have h : (∫ x, ‖remainder ε u D x - kernel ε R C D x‖) =
      ∫ x, R^(2*dim ε) * ‖remainder ε u C (R • x)‖ := by
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0:R3)] with x hx
    rw [difference he hu hz hR C D hx,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hR.le _)]
  rw [h,integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun x => ‖remainder ε u C x‖) R (hR := hR.le),show Module.finrank ℝ R3 = 3 by simp [R3],
    smul_eq_mul,← mul_assoc,← div_eq_mul_inv,← Real.rpow_natCast R 3,← Real.rpow_sub hR]
  push_cast
  rw [exponent,show 3-2*power ε-3 = -(2*power ε) by ring]

include he hu hz hl in
lemma distance_limit (C D : Sm) :
    Tendsto (fun n : ℕ => ∫ x, ‖remainder ε u D x - kernel ε ((L:ℝ)^n) C D x‖)
      atTop (𝓝 0) := by
  have hp : 0 < 2*power ε := by linarith [(power_interval he).1]
  have ht := ((tendsto_rpow_neg_atTop hp).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hl : 1 < (L:ℝ)))).mul_const
      (∫ x, ‖remainder ε u C x‖)
  rw [zero_mul] at ht
  exact ht.congr fun n => (distance he hu hz (zero_lt_one.trans_le (radius hl n)) C D).symm

end Shift

-- Keep the Fourier data in the common endpoint interface. Compactness
-- itself uses only the exterior identities and the profile of `u`.
set_option linter.unusedVariables false in
theorem band_compact {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) {L : ℕ} (hl : 1 < L)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0) (C D : Sm)
    (hc : ∀ x : R3, 1 < ‖x‖ → DCutoff.eval C x = low F (power ε) x)
    (hd : ∀ x : R3, 1 < ‖x‖ → DCutoff.eval D x = low F (power ε) x) (n : ℕ) :
    Volume.CompactPath (bandOf L ε n C D) := by
  let R := (L:ℝ)^n
  have hR := Shift.radius hl n
  have hp : 0 < R := zero_lt_one.trans_le hR
  refine HasCompactSupport.intro (isCompact_closedBall (0:E3) R) fun x hx => ?_
  rw [mem_closedBall_zero_iff,not_le] at hx
  have hy : 1 < ‖R⁻¹ • DCutoff.euclid x‖ := by
    rw [norm_smul_of_nonneg (by positivity),lt_inv_mul_iff₀ hp,mul_one]
    exact hx.trans_le (toLp_ge x)
  have h := Shift.kernel_zero he hu hz hc hd hR hy
  change (R^(2*dim ε) * DCutoff.eval C (R • R⁻¹ • DCutoff.euclid x) -
    DCutoff.eval D (R⁻¹ • DCutoff.euclid x)) = 0 at h
  rw [smul_inv_smul₀ hp.ne',sub_eq_zero] at h
  change DCutoff.eval C (DCutoff.euclid x) -
    R^(-(2*dim ε)) * DCutoff.eval D (R⁻¹ • DCutoff.euclid x) = 0
  rw [← h,Real.rpow_neg hp.le,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hp _).ne',sub_self]

end
end ConformalQFT.Lattice.Bridge
