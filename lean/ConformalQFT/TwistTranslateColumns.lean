import ConformalQFT.TwistTranslatePrefix
import ConformalQFT.TwistTranslateSource

/-! On any column where the source is nonzero the short-range covariance
agrees with the infinite-lattice one all the way up to the faces of the
box. We bound every nonzero image in the signed periodization separately. -/
namespace ConformalQFT.Lattice.Mesh.Prefix
open MeasureTheory Set ConformalPhi4 Flow Flow.FC
open ConformalPhi4.BMS (scalingDimension)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1600000

variable {a H L k : ℕ} {f : R3 → ℝ}

private lemma image_distance (ha : 4 ≤ a) (hH : 0 < H)
    (hf : ∀ x, (a:ℝ)/4 ≤ ‖x‖ → f x = 0)
    (i : Box (a*H)) {z : Site} (hz : f (point H z) ≠ 0)
    {w : Site} (hw : w ≠ 0) :
    H ≤ distance (i.val - z - (a*H) • w) := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hw
  have h₁ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp i.property l)
  have h₂ := coord_small hH hf hz l
  have h₃ := abs_le.mp (le_refl |z l|)
  have h₄ : ((a*H:ℕ):ℤ) ≤ |((a*H) • w) l| := by
    rw [Pi.smul_apply,nsmul_eq_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs hl)
  have h₅ : 4*H ≤ a*H := Nat.mul_le_mul_right H ha
  have ht : (H:ℤ) ≤ |(i.val - z - (a*H) • w) l| := by
    rw [Pi.sub_apply,Pi.sub_apply]
    rcases le_abs.mp h₄ with h|h
    · exact le_abs.mpr (Or.inr (by omega))
    · exact le_abs.mpr (Or.inl (by omega))
  rw [← Int.natCast_natAbs] at ht
  exact (Int.ofNat_le.mp ht).trans (Finset.single_le_sum
    (f := fun j => ((i.val - z - (a*H) • w) j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {s ε : ℝ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hs : s ∈ Ioo (3/4:ℝ) 1) (hl : 1 < L) (ha : 4 ≤ a)
    (hf : ∀ x, (a:ℝ)/4 ≤ ‖x‖ → f x = 0)

include hB hF hs hl ha hf in
lemma step_column (i : Box (a*L^k)) {z : Site} (hz : f (point (L^k) z) ≠ 0)
    {r : ℕ} (hr : r < k) :
    twistedStep F s L (a*L^k) r (i.val-z) =
      Shell.fluctuation F s ((3-2*s)/2) L r (i.val-z) := by
  have hp := zero_lt_one.trans hl
  rw [twistedStep,period,tsum_eq_single 0]
  · simp
  intro w hw
  have hd := image_distance ha (pow_pos hp k) hf i hz hw
  have ht : (L:ℝ)^(r+1) ≤ distance (i.val-z-(a*L^k) • w) := by
    exact_mod_cast (Nat.pow_le_pow_right hp hr).trans hd
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl.le
  rw [Shell.fluctuation_range hB hF ⟨by linarith [hs.1],hs.2⟩ _ hL r _
    (by linarith [one_le_pow₀ hL (n := r+1)]),mul_zero]

include hB hF hn hs hl ha hf in
lemma kernel_column (i : Box (a*L^k)) {z : Site} (hz : f (point (L^k) z) ≠ 0) :
    kernel F s L (a*L^k) k (i.val-z) =
      ((L^k:ℕ):ℝ)^(-(2*((3-2*s)/2))) * prefixCov F s L k (i.val-z) := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl.le
  rw [Nat.cast_pow,← unwrapped hn hs hL k (i.val-z),kernel]
  exact Finset.sum_congr rfl fun r hr =>
    congrArg (_ * ·) (step_column hB hF hs hl ha hf i hz (Finset.mem_range.mp hr))

private lemma scale_entry {H : ℝ} (hp : 0 < H) (Δ c v : ℝ) :
    H^(-(2*Δ)) * c * (H^(Δ-3) * v) = H^(-Δ) * (c*v/H^3) := by
  have h : H^(-(2*Δ)) = H^(-Δ) * H^(-Δ) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  rw [h,div_eq_mul_inv,← scale_source hp Δ]
  ring

include hB hF hn hl ha hf in
theorem action (he : ε ∈ Ioc (0:ℝ) (1/5)) (ψ : Sm)
    (hp : ∀ i : Box (a*L^k), DCutoff.eval ψ (point (L^k) i.val) =
      shift F (power ε) L k f (point (L^k) i.val)) :
    let N := a*L^k
    Matrix.toEuclideanCLM (𝕜 := ℝ) (onBox N (kernel F (power ε) L N k))
        (weight N (L^k) (scalingDimension ε) f) = sample N L k ε ψ := by
  intro N
  have hs' := power_interval he
  have hs : power ε ∈ Ioo (3/4:ℝ) 1 := ⟨hs'.1,by linarith [hs'.2]⟩
  have hH := pow_pos (zero_lt_one.trans hl) k
  ext i
  change (∑ j : Box N, kernel F (power ε) L N k (i.val-j.val) *
    (((L^k:ℕ):ℝ)^(scalingDimension ε-3) * f (point (L^k) j.val))) =
      sample N L k ε ψ i
  rw [sample_eval,hp,shift_box F (power ε) k hH hf,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : f (point (L^k) j.val) = 0
  · simp [hz]
  rw [kernel_column hB hF hn hs hl ha hf i hz,Contour.dimension]
  exact scale_entry (by exact_mod_cast hH) _ _ _

end
end ConformalQFT.Lattice.Mesh.Prefix
