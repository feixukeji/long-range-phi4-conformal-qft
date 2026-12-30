import ConformalQFT.MeshGaussian
import ConformalQFT.MeshSource

/-! Covariance of the independent shells in the units of the original
lattice. The periodized covariance is valid on the whole box; the
unperiodized calculation below will be used on columns meeting the source. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 ProbabilityTheory Matrix
open scoped SchwartzMap Real FourierTransform MatrixOrder
open private gaussian_split from ConformalQFT.MeshGaussian
noncomputable section
set_option maxHeartbeats 1500000

namespace Prefix

def kernel (F : ℝ → ℝ) (s L : ℝ) (N k : ℕ) (z : Site) :=
  ∑ r ∈ Finset.range k, ((L^r)^(-((3-2*s)/2)))^2 * twistedStep F s L N r z

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {s L : ℝ} {N k : ℕ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hs : s ∈ Ioo (3/4:ℝ) 1) (hL : 1 ≤ L) (hN : Odd N)

lemma kernel_succ (F : ℝ → ℝ) (s L : ℝ) (N k : ℕ) (z : Site) :
    kernel F s L N (k+1) z = kernel F s L N k z +
      ((L^k)^(-((3-2*s)/2)))^2 * twistedStep F s L N k z :=
  Finset.sum_range_succ _ _

include hB hF hn hs hL hN in
theorem kernel_pos (hbox : L^k ≤ N) : (onBox N (kernel F s L N k)).PosSemidef := by
  induction k with
  | zero =>
    have he : onBox N (kernel F s L N 0) = 0 := by ext; simp [onBox,kernel]
    rw [he]
    exact PosSemidef.zero
  | succ k ih =>
    have he : onBox N (kernel F s L N (k+1)) = onBox N (kernel F s L N k) +
        ((L^k)^(-((3-2*s)/2)))^2 • onBox N (twistedStep F s L N k) := by
      ext i j
      exact kernel_succ _ _ _ _ _ _
    rw [he]
    exact (ih ((pow_le_pow_right₀ hL k.le_succ).trans hbox)).add
      ((twistedStep_pos hB hF hn hs hL hN hbox).smul (sq_nonneg _))

include hB hF hn hs hL hN in
/-- A prefix of arbitrary length convolves with the remaining independent law. -/
theorem assemble_eq (hbox : L^k ≤ N) (μ : Measure (Vector N)) [IsProbabilityMeasure μ] :
    assemble F s L N k μ = gaussian N (kernel F s L N k) ∗ μ := by
  induction k generalizing μ with
  | zero =>
    have he : onBox N (kernel F s L N 0) = 0 := by ext; simp [onBox,kernel]
    simp [assemble,gaussian,he,multivariateGaussian]
  | succ k ih =>
    have hb := (pow_le_pow_right₀ hL k.le_succ).trans hbox
    have hp := kernel_pos hB hF hn hs hL hN hb
    have ht := twistedStep_pos hB hF hn hs hL hN hbox
    let r := (L^k)^(-((3-2*s)/2))
    have he (z : Site) : kernel F s L N (k+1) z =
        (1:ℝ)^2 * kernel F s L N k z + r^2 * twistedStep F s L N k z := by
      rw [one_pow,one_mul,kernel_succ]
    have hh : gaussian N (kernel F s L N (k+1)) =
        gaussian N (kernel F s L N k) ∗
        scaleLaw N (twistedStep F s L N k) (L^k) ((3-2*s)/2) := by
      simpa [scaleLaw,r] using gaussian_split hp ht he
    rw [hh,Measure.conv_assoc]
    exact ih hb (scaleLaw N (twistedStep F s L N k) (L^k) ((3-2*s)/2) ∗ μ)

include hn hs hL in
lemma unwrapped (k : ℕ) (z : Site) :
    let Δ := (3-2*s)/2
    (∑ r ∈ Finset.range k, ((L^r)^(-Δ))^2 * Shell.fluctuation F s Δ L r z) =
      (L^k)^(-(2*Δ)) * prefixCov F s L k z := by
  intro Δ
  have hp := zero_lt_one.trans_le hL
  let C (r : ℕ) := (L^r)^(-(2*Δ)) * Shell.covariance F s Δ L r z
  have ht (r : ℕ) : ((L^r)^(-Δ))^2 * Shell.fluctuation F s Δ L r z = C r - C (r+1) := by
    unfold C
    rw [Shell.split hs F.continuous.measurable hn Δ hL r z,
      ← Real.rpow_mul_natCast (pow_pos hp r).le,
      show -Δ*((2:ℕ):ℝ) = -(2*Δ) by push_cast; ring,
      pow_succ L,Real.mul_rpow (pow_pos hp r).le hp.le,neg_mul]
    ring
  simp_rw [ht]
  rw [Finset.sum_range_sub']
  change C 0 - C k = (L^k)^(-(2*Δ)) *
    (((L^k)^(2*Δ) * Shell.covariance F s Δ L 0 z)^1 - (Shell.covariance F s Δ L k z)^1)
  rw [pow_one,pow_one,mul_sub,← mul_assoc,← Real.rpow_add (pow_pos hp k),neg_add_cancel,
    Real.rpow_zero,one_mul]
  simp only [C,pow_zero,Real.one_rpow,one_mul]

end Prefix
end
end ConformalQFT.Lattice.Mesh
