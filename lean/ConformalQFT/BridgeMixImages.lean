import ConformalQFT.BridgeMixBand

/-! Change to coarse coordinates, then wrap the convolution. Compact
support gives a common finite set of images for all source points. -/
namespace ConformalQFT.Lattice.Bridge.Mix
open MeasureTheory ProbabilityTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling
open Volume (CompactPath wrap)
open DCutoff (move euclid eval)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

def coarseBand (s Δ : ℝ) (G : Sm) (x : E3) : ℝ := (s^Δ)^2 * (G:E3 → ℝ) (s • x)

lemma coarse_cont (s Δ : ℝ) (G : Sm) : Continuous (coarseBand s Δ G) :=
  continuous_const.mul ((sm_cont G).comp (continuous_const_smul _))

lemma coarse_compact {s : ℝ} (hs : 0 < s) (Δ : ℝ) {G : Sm} (hc : CompactPath G) :
    HasCompactSupport (coarseBand s Δ G) :=
  HasCompactSupport.mul_left (f := fun _ => (s^Δ)^2)
    (hc.comp_homeomorph (Homeomorph.smulOfNeZero s hs.ne'))

lemma coarse_formula {L : ℕ} (hl : 1 ≤ L) (ε : ℝ) (n : ℕ) (C D : Sm) (x : E3) :
    coarseBand ((L:ℝ)^n) (dim ε) (bandOf L ε n C D) x =
      ((L:ℝ)^n)^(2*dim ε) * (C:E3 → ℝ) ((L:ℝ)^n • x) - (D:E3 → ℝ) x := by
  have hp := dilation_pos hl n
  let s := (L:ℝ)^n
  change (s^(dim ε))^2 * ((C:E3 → ℝ) (s • x) -
    s^(-(2*dim ε)) * (D:E3 → ℝ) (s⁻¹ • s • x)) = _
  rw [inv_smul_smul₀ hp.ne',← Real.rpow_mul_natCast hp.le,
    show dim ε * ↑(2:ℕ) = 2*dim ε by push_cast; ring,Real.rpow_neg hp.le,
    mul_sub,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hp _).ne']

lemma convolution {L n : ℕ} (hl : 1 ≤ L) {ε : ℝ} {C D H : Sm} {f : Test}
    (he : ∀ x, eval H x = shiftBy L ε n C D f x) (x : E3) :
    (H:E3 → ℝ) x = ∫ y, (f ∘ euclid) y *
      coarseBand ((L:ℝ)^n) (dim ε) (bandOf L ε n C D) (x-y) := by
  change eval H (euclid x) = _
  rw [he,shiftBy,← int_R3]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [coarse_formula hl]
  rfl

lemma wrap_convolution {j q : E3 → ℝ} {H : Sm} {a : ℕ} [NeZero a]
    (hj : Ward1.BC j) (hq : Continuous q) (hc : HasCompactSupport q)
    (hh : CompactPath H) (he : ∀ x, (H:E3 → ℝ) x = ∫ y, j y * q (x-y)) (x : E3) :
    (∫ y, j y * ∑' z : Volume.Grid, q (x-y+move a z)) = (wrap a hh:E3 → ℝ) x := by
  obtain ⟨b,hb⟩ := hj.supp
  obtain ⟨c,hc'⟩ := (Metric.isBounded_iff_subset_closedBall (0:E3)).mp hc.isCompact.isBounded
  have hp : (0:ℝ) < a := by exact_mod_cast NeZero.pos a
  obtain ⟨r,hr⟩ := exists_nat_gt ((c+‖x‖+b)/(a:ℝ))
  let S := box 0 r
  have hz (z : Volume.Grid) (hn : z ∉ S) (y : E3) : j y * q (x-y+move a z) = 0 := by
    by_cases hy : b < ‖y‖
    · rw [hb y hy,zero_mul]
    by_cases hw : q (x-y+move a z) = 0
    · rw [hw,mul_zero]
    have ht : ‖x-y+move a z‖ ≤ c := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using
        hc' (subset_tsupport q (show x-y+move a z ∈ Function.support q from hw))
    have hm : ‖move a z‖ ≤ c+‖x‖+b := by
      have hu := norm_sub_le (x-y+move a z) (x-y)
      rw [add_sub_cancel_left] at hu
      linarith [norm_sub_le x y]
    exfalso
    apply hn
    refine mem_box.mpr fun i => ?_
    have hu : ‖(a:ℝ)*(z i:ℝ)‖ ≤ c+‖x‖+b := (norm_le_pi_norm (move a z) i).trans hm
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp,mul_comm,← le_div_iff₀ hp] at hu
    rw [Pi.zero_apply,sub_zero]
    exact_mod_cast (hu.trans_lt hr).le
  have h₁ (y) : j y * ∑' z : Volume.Grid, q (x-y+move a z) =
      ∑ z ∈ S, j y * q (x-y+move a z) := by
    rw [← tsum_mul_left]; exact tsum_eq_sum fun z h => hz z h y
  have h₂ (z : Volume.Grid) : (H:E3 → ℝ) (x+move a z) = ∫ y, j y * q (x-y+move a z) := by
    rw [he]
    simp_rw [add_sub_right_comm x (move a z)]
  change _ = ∑' z : Volume.Grid, (H:E3 → ℝ) (x+move a z)
  simp_rw [h₁,h₂]
  erw [integral_finsetSum S (fun z _ => (hj.mul_cont (hq.comp
    (show Continuous (fun y => x-y+move a z) by fun_prop))).integrable)]
  symm
  exact tsum_eq_sum fun z h => by simp_rw [hz z h]; simp

end
end ConformalQFT.Lattice.Bridge.Mix
