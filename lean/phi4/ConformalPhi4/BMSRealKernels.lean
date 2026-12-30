import ConformalPhi4.BMSKernel

/-! The real B13 kernel space and its B5 dilation. -/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace ConformalPhi4.BMS

/-- A weighted kernel is real when its stored equivalence classes are real almost everywhere. -/
def RealKernelData (d : KernelData) : Prop := ∀ p, ∀ᵐ x : R3 ∂volume, (d p x).im = 0

theorem WeightedKernels.real_rep_iff (w : WeightedKernels) :
    (∀ p, ∀ᵐ x : R3 ∂volume, (w.rep p x).im = 0) ↔ RealKernelData w.data := by
  constructor
  · intro h p
    filter_upwards [w.weight_rep p, h p] with x hx hr
    rw [← hx, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hr]
    simp only [mul_zero, zero_mul, add_zero]
  · intro h p
    filter_upwards [h p] with x hr
    by_cases hx : x ∈ Metric.ball (0 : R3) 1
    · rw [WeightedKernels.rep, indicator_of_mem hx, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, hr]
      simp only [mul_zero, zero_mul, add_zero]
    · rw [WeightedKernels.rep, indicator_of_notMem hx, Complex.zero_im]

/-- The closed-algebra operations used by the real critical flow preserve real kernels. -/
noncomputable def realKernelSpace : Submodule ℝ kernelSpace where
  carrier := {w | RealKernelData w.val}
  zero_mem' := by
    intro p
    change ∀ᵐ x : R3 ∂volume, (((0 : Lp ℂ ∞ (volume : Measure R3)) : R3 → ℂ) x).im = 0
    exact (Lp.coeFn_zero ℂ ∞ (volume : Measure R3)).mono fun _ h => congrArg Complex.im h
  add_mem' := by
    intro w v hw hv p
    change ∀ᵐ x : R3 ∂volume, ((w.val p + v.val p) x).im = 0
    filter_upwards [Lp.coeFn_add (w.val p) (v.val p), hw p, hv p] with x h hx hy
    rw [h, Pi.add_apply, Complex.add_im, hx, hy, add_zero]
  smul_mem' := by
    intro s w hw p
    change ∀ᵐ x : R3 ∂volume, ((s • w.val p) x).im = 0
    filter_upwards [Lp.coeFn_smul s (w.val p), hw p] with x h hx
    rw [h, Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hx]
    simp only [mul_zero, zero_mul, add_zero]

theorem realKernelSpace_rep (w : realKernelSpace) (p : Fin 3) :
    ∀ᵐ x : R3 ∂volume, ((toWeighted w.val).rep p x).im = 0 := by
  apply (WeightedKernels.real_rep_iff _).2 _ p
  rw [toWeighted_data]
  exact w.property

theorem kernelDilation_real {L : ℝ} (hL : 1 ≤ L) (Δ : ℝ) {w : kernelSpace}
    (hw : w ∈ realKernelSpace) : kernelDilation hL Δ w ∈ realKernelSpace := by
  let u := toWeighted w
  have hu : RealKernelData u.data := by rw [show u.data = w.val from toWeighted_data w]; exact hw
  intro p
  change ∀ᵐ x : R3 ∂volume, (((u.dilate L Δ hL).data p) x).im = 0
  have hsm := quasiMeasurePreserving_smul (volume : Measure R3) (zero_lt_one.trans_le hL).ne'
  have hrep : (((u.dilate L Δ hL).data p) : R3 → ℂ) =ᵐ[volume] u.dilatedData L Δ p := by
    unfold WeightedKernels.dilate
    apply MemLp.coeFn_toLp
    let c := L ^ (2 * ((p.val : ℝ) + 1) * Δ - kernelExponent p)
    have hm : AEStronglyMeasurable (u.dilatedData L Δ p) volume :=
      ((Lp.aestronglyMeasurable (u.data p)).comp_quasiMeasurePreserving hsm).const_smul c
    apply memLp_top_of_bound hm (‖c‖ * lpNorm (u.data p : R3 → ℂ) ∞ volume)
    filter_upwards [hsm.ae (ae_le_lpNorm_exponent_top (Lp.memLp (u.data p)))] with x hx
    change ‖c • u.data p (L • x)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg c)
  have hreal := hsm.ae (hu p)
  filter_upwards [hrep, hreal] with x hx hr
  rw [hx, WeightedKernels.dilatedData, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hr]
  simp only [mul_zero, zero_mul, add_zero]

/-- B5 dilation restricts to the real kernel subspace. -/
noncomputable def realKernelDilation {L : ℝ} (hL : 1 ≤ L) (Δ : ℝ) :
    realKernelSpace →ₗ[ℝ] realKernelSpace :=
  (kernelDilation hL Δ).restrict (fun _ hw => kernelDilation_real hL Δ hw)

end ConformalPhi4.BMS
