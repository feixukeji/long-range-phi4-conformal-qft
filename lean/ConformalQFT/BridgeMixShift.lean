import ConformalQFT.BridgeMixImages
import ConformalQFT.BridgeMixTilt

/-! The covariance with the fine source is exactly the rescaled wrap
of its coarse convolution. The shift is valid at every positive period;
only the final replacement of the variance requires a large period. -/
namespace ConformalQFT.Lattice.Bridge.Mix
open MeasureTheory ProbabilityTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS
open Volume (CompactPath wrap bareSource bareSource_BC)
open BMS.FluctuationLaw
open DCutoff (euclid eval move shift)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5700
set_option Elab.async false

variable {L n a : ℕ} {ε s r : ℝ} {C D G H : Sm} {γ : Measure Sm} {f : Test}

lemma scaled_images (h : Periodic G (r*s) γ) (Δ : ℝ) (x y : E3) :
    (s^Δ)^2 * (∫ ζ, (ζ:E3 → ℝ) (s • x) * (ζ:E3 → ℝ) (s • y) ∂γ) =
      ∑' z : Volume.Grid, coarseBand s Δ G (x-y+move r z) := by
  have ht := h.2.2.2.1 (euclid (s • x)) (euclid (s • y))
  change (s^Δ)^2 * (∫ ζ, eval ζ (euclid (s • x)) * eval ζ (euclid (s • y)) ∂γ) = _
  rw [ht,← tsum_mul_left]
  refine tsum_congr fun z => ?_
  have he : euclid (s • x) - euclid (s • y) + shift (r*s) z =
      euclid (s • (x-y+move r z)) := by
    rw [smul_add,smul_sub,map_add,map_sub,map_smul euclid s (move r z)]
    change _ + shift (r*s) z = _ + s • shift r z
    rw [shift,shift,smul_smul,mul_comm s r]
  rw [he]
  rfl

lemma push_bare (hs : 0 < s) (Δ : ℝ) (f : Test) (F : E3 → ℝ) :
    (∫ x, bareSource s Δ f x * F x) = s^Δ * ∫ y, (f ∘ euclid) y * F (s • y) := by
  rw [bareSource,Volume.push_source (inv_pos.mpr hs),Real.inv_rpow hs.le,
    Real.rpow_neg hs.le,inv_inv,inv_inv]

lemma scaled_covariance [NeZero a] (hs : 0 < s) (Δ : ℝ) (hc : CompactPath G)
    (h : Periodic G ((a:ℝ)*s) γ) (hf : HasCompactSupport f) (hh : CompactPath H)
    (he : ∀ x, (H:E3 → ℝ) x = ∫ y, (f ∘ euclid) y * coarseBand s Δ G (x-y)) (x : E3) :
    s^Δ * (∫ ζ, (ζ:E3 → ℝ) (s • x) * smearSource (bareSource s Δ f) ζ ∂γ) =
      (wrap a hh:E3 → ℝ) x := by
  rw [← wrap_convolution (Volume.test_bc hf) (coarse_cont s Δ G) (coarse_compact hs Δ hc) hh he,
    h.smear_cov (bareSource_BC hs Δ hf),
    push_bare hs Δ f (fun y => ∫ ζ, (ζ:E3 → ℝ) (s • x) * (ζ:E3 → ℝ) y ∂γ),
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← scaled_images h Δ x y]
  ring

theorem source_cov [NeZero a] (hl : 1 ≤ L) (hc : CompactPath (bandOf L ε n C D))
    (hf : HasCompactSupport f) (hh : CompactPath H) (he : ∀ x, eval H x = shiftBy L ε n C D f x)
    (h : Periodic (bandOf L ε n C D) ((a:ℝ)*((L:ℝ)^n)) γ) (x : E3) :
    (∫ ζ, (ζ:E3 → ℝ) x * Bridge.sourceAt L ε n f ζ ∂γ) =
      (scaleBy L ε n (wrap a hh):E3 → ℝ) x := by
  have hp := dilation_pos hl n
  have ht := scaled_covariance hp (dim ε) hc h hf hh (convolution hl he) (((L:ℝ)^n)⁻¹ • x)
  rw [smul_inv_smul₀ hp.ne'] at ht
  rw [scaleBy,scl_apply,← ht,Real.rpow_neg hp.le,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hp _).ne']
  rfl

lemma source_shift (hl : 1 ≤ L) (ε : ℝ) (n : ℕ) (f : Test) (H : Sm) :
    Bridge.sourceAt L ε n f (scaleBy L ε n H) = ∫ x, f x * eval H x := by
  have hp := dilation_pos hl n
  rw [Bridge.sourceAt,Volume.bareSource_smear hp]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  let s := (L:ℝ)^n
  change s^(dim ε) * (s^(-dim ε) * eval H (s⁻¹ • s • x)) * f x = f x * eval H x
  rw [inv_smul_smul₀ hp.ne',Real.rpow_neg hp.le,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hp _).ne',mul_comm]

lemma variance_value (hl : 1 ≤ L) (ε : ℝ) (n : ℕ) (hf : HasCompactSupport f)
    (hh : CompactPath H) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], Bridge.sourceAt L ε n f (scaleBy L ε n (wrap a hh)) =
      ∫ x, f x * eval H x := by
  obtain ⟨b,hb⟩ := (Volume.test_bc hf).supp
  filter_upwards [Volume.wrap_range hh b] with a ha _
  rw [source_shift hl]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : b < ‖x.ofLp‖
  · have hfx : f x = 0 := hb x.ofLp hx
    rw [hfx,zero_mul,zero_mul]
  exact congrArg (f x * ·) (ha x.ofLp (le_of_not_gt hx))

end
end ConformalQFT.Lattice.Bridge.Mix
