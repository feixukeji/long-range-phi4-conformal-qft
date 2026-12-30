import ConformalPhi4.WardSlopeJet

/-! The block integral of a weighted derivative is an activity with
the full order-nine jet bound. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ContDiff
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical Projection Spatial
set_option maxHeartbeats 1400000
variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (x : X)
  (B : TraceBound σ hσ X) {h : ℝ} {z : E3} {g m c : ℝ}
local notation "VX" => Field σ hσ X
variable {w : E3 → ℝ} (hw : Continuous w) (hi : Integrable w) (hh : 0 < h)

include B hh in
theorem kernelSlope_jet (z : E3) (φ : VX) :
    JetBound h φ (kernelSlope x w g m c z)
      ((size h φ)^3 * slopeCost g m c h * ENNReal.ofReal |w z|) := by
  unfold kernelSlope
  by_cases hz : z ∈ cube x.val.pos
  · have ht : JetBound h φ (fun _ => (w z:ℂ)) (ENNReal.ofReal |w z|) :=
      ⟨Regular.const _,by simpa [Real.norm_eq_abs] using fieldJet_const_le φ h (w z:ℂ)⟩
    have hj := ht.mul (slope_jet x hz B g m c hh φ) hh.le
    rw [mul_comm] at hj
    simpa only [if_pos hz] using hj
  simp only [if_neg hz]
  exact ⟨Regular.const _,(fieldJet_const_le φ h (0:ℂ)).trans (by simp)⟩

include B hw hi hh in
theorem kernelSlope_dom (g m c : ℝ) :
    ∃ K : E3 → Activity σ hσ X, (∀ z, (K z).toFun = kernelSlope x w g m c z) ∧
      SharpDom (volume.restrict (cb x.val)) K := by
  choose K hK using fun z => (kernelSlope_jet x B (w := w) (g := g) (m := m) (c := c) hh z 0).1
  refine ⟨K,hK,SharpDom.of_jet hh ?_ ?_⟩
  · intro j hj φ
    simp only [hK]
    exact kernelSlope_meas x B hw j hj φ
  intro φ
  obtain ⟨C,hC,hs⟩ := size_locally B hh φ
  let q := C^3 * slopeCost g m c h
  have hq : q ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) (slopeCost_fin _ _ _ _)
  have hi' : Integrable (fun z => |w z|) (volume.restrict (cb x.val)) := hi.abs.restrict
  refine ⟨_,hs,_,hi'.const_mul q.toReal,fun _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _),
    fun z ψ hψ => ?_⟩
  rw [hK,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hq]
  exact (kernelSlope_jet x B hh z ψ).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hψ 3) zero_le) zero_le)

def avgSlope (x : X) (w : E3 → ℝ) (g m c : ℝ) (φ : VX) :=
  ∫ z in cb x.val, (w z : ℂ) * slope x z g m c φ

def avgPrice (w : E3 → ℝ) (g m c h : ℝ) :=
  slopeCost g m c h * ENNReal.ofReal (∫ z, |w z|)

lemma avgPrice_fin (w : E3 → ℝ) (g m c h : ℝ) : avgPrice w g m c h ≠ ⊤ :=
  ENNReal.mul_ne_top (slopeCost_fin _ _ _ _) ENNReal.ofReal_ne_top

include B hw hi hh in
theorem avgSlope_bound (g m c : ℝ) :
    Regular (avgSlope (hσ := hσ) x w g m c) ∧
      Budget h 3 (avgSlope (hσ := hσ) x w g m c) (avgPrice w g m c h) := by
  obtain ⟨K,hK,hd⟩ := kernelSlope_dom x B hw hi hh g m c
  have he : avgSlope (hσ := hσ) x w g m c = fun φ => ∫ z in cb x.val, K z φ := by
    funext φ
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (cb_meas x.val)] with z hz
    rw [hK,kernelSlope,if_pos (cb_sub_cube hz)]
  rw [he]
  refine ⟨⟨hd.average B,rfl⟩,fun φ => ?_⟩
  let q := size h φ ^ 3 * slopeCost g m c h
  have hq : q ≠ ⊤ := ENNReal.mul_ne_top (by unfold size; finiteness) (slopeCost_fin _ _ _ _)
  have hi' : Integrable (fun z => |w z|) (volume.restrict (cb x.val)) := hi.abs.restrict
  refine (hd.average_jet_le B h φ (hi'.const_mul q.toReal)
    (fun _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (fun z => ?_)).trans ?_
  · rw [hK,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hq]
    exact (kernelSlope_jet x B hh z φ).2
  rw [integral_const_mul,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hq,
    avgPrice,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (setIntegral_le_integral hi.abs (Eventually.of_forall fun z => abs_nonneg _))) zero_le

end
end ConformalPhi4.BMS.Wick
