import ConformalPhi4.WardWickNorm

/-! Differentiation under the Gaussian integral for polynomial times P.
The proof uses the reference radius throughout. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}
open Projection Spatial
variable {z : E3} (x : X) (hz : z ∈ cube x.val.pos) (j : Power)
  (B : TraceBound σ hσ X) {Z : Finset Blk} (ho : Odd L)
  (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
local notation "VX" => Field σ hσ X
open Topology
local notation "R" => restrictSmooth σ hσ X
local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

lemma size_add (hh : 0 < h) (ζ φ : VX) :
    size h (ζ + φ) ≤ size h ζ * size h φ := by
  have hp := div_nonneg (apply_nonneg (directionNorm σ hσ X) ζ) hh.le
  have hq := div_nonneg (apply_nonneg (directionNorm σ hσ X) φ) hh.le
  unfold size
  rw [← ENNReal.ofReal_mul (add_nonneg hp zero_le_one)]
  apply ENNReal.ofReal_le_ofReal
  have hm := div_le_div_of_nonneg_right (map_add_le_add (directionNorm σ hσ X) ζ φ) hh.le
  rw [add_div] at hm
  linarith only [mul_nonneg hp hq,hm]

include B in
lemma size_locally (hh : 0 < h) (φ : VX) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ ψ in 𝓝 φ, size h ψ ≤ C := by
  obtain ⟨a,ha,hb⟩ := B
  refine ⟨ENNReal.ofReal (a*(‖φ‖+1)/h + 1),ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (by linarith : ‖φ‖ < ‖φ‖+1))] with ψ hψ
  exact ENNReal.ofReal_le_ofReal (add_le_add_left
    (div_le_div_of_nonneg_right ((hb ψ).trans
      (mul_le_mul_of_nonneg_left (le_of_lt hψ) ha)) hh.le) _)

include B in
theorem local_dom {μ : Measure Sm} {h : ℝ} (hh : 0 < h) (n : ℕ)
    (F : VX → VX → ℂ) (hf : ContDiff ℝ 9 (Function.uncurry F)) (hr : ∀ z, Regular (F z))
    {b : ℝ≥0∞} (hb : b ≠ ⊤) (r : Sm → ℝ) (hp : ∀ ζ, 0 ≤ r ζ) (hi : Integrable r μ)
    (hF : ∀ ζ φ, fieldJet h (F (R ζ)) φ ≤ b * size h φ ^ n * ENNReal.ofReal (r ζ)) :
    ∃ K : Sm → Activity σ hσ X, (∀ ζ, (K ζ).toFun = F (R ζ)) ∧ SharpDom μ K := by
  choose w hw using hr
  let K := fun ζ => w (R ζ)
  refine ⟨K,fun ζ => hw _,SharpDom.of_jet hh ?_ ?_⟩
  · intro j hj x
    let (l : Blk) : SecondCountableTopology (BlockL2 l) := Lp.SecondCountableTopology
    simp only [K,hw]
    exact (continuous_right_jet hf j hj x).comp_aestronglyMeasurable
      (restrictSmooth_measurable σ hσ X).aestronglyMeasurable
  intro x
  obtain ⟨C,hC,hs⟩ := size_locally B hh x
  have hc : b * C^n ≠ ⊤ := by finiteness
  refine ⟨_,hs,_,hi.const_mul (b * C^n).toReal,
    fun ζ => mul_nonneg ENNReal.toReal_nonneg (hp ζ),fun ζ y hy => ?_⟩
  change fieldJet h (w (R ζ)) y ≤ _
  rw [hw,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hc]
  exact (hF ζ y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hy n) zero_le) zero_le)

end
end ConformalPhi4.BMS.Wick
