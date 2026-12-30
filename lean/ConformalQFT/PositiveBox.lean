import ConformalQFT.BoxLimit
import ConformalQFT.Process

/-! Existence of the finite approximations in §2.1. -/
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate ComplexOrder
namespace ConformalQFT
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1200000

namespace Sample

theorem twisted_exists {s T : ℝ} {w : Twist.Index → ℝ}
    (hs : s ∈ Ioo (3/4:ℝ) 1) (hT : 0 < T) (hw : ∀ m, 0 ≤ w m) (hsum : Summable w) :
    ∃ μ : Measure Sample, IsProbabilityMeasure μ ∧ Twisted μ s T w := by
  have hs' : s ∈ Ioo (1/2:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  obtain ⟨C,hC,h⟩ := Twist.increment_of_summable hs hT hw hsum
  exact continuous_gaussian (Twist.ordinary hs' hT hw hsum) hC (by norm_num : (0:ℝ)<1/4) h

theorem positive_box {ε T : ℝ} {w : Twist.Index → ℝ}
    (he : ε ∈ Ioo (0:ℝ) 1) (hT : 0 < T)
    (hw : ∀ m, 0 ≤ w m) (hsum : Summable w) :
    ∃ μ : Measure Sample, IsProbabilityMeasure μ ∧ Twisted μ (power ε) T w ∧
    ∀ (v g m : ℝ), 0 < g →
      IsProbabilityMeasure (tilted μ T v g m) ∧
      ∀ F : Sample → ℂ, Measurable[onSet (halfBox T)] F → (∃ B, ∀ ω, ‖F ω‖ ≤ B) →
        (∫ ω, conj (F (bounce Plane.time ω)) * F ω ∂tilted μ T v g m).im = 0 ∧
        0 ≤ (∫ ω, conj (F (bounce Plane.time ω)) * F ω ∂tilted μ T v g m).re := by
  have hs : power ε ∈ Ioo (3/4:ℝ) 1 := by
    unfold power; constructor <;> linarith [he.1,he.2]
  obtain ⟨μ,hμ,hg⟩ := twisted_exists hs hT hw hsum
  refine ⟨μ,hμ,hg,fun v g m h => ⟨tilted_prob μ T v g m h,?_⟩⟩
  rintro F hf ⟨B,hB⟩
  have hh := twisted_positive (v := v) (m := m) ⟨by linarith [hs.1],hs.2⟩ hT hw hsum hg h hf hB
  exact ⟨(Complex.nonneg_iff.mp hh).2.symm,(Complex.nonneg_iff.mp hh).1⟩

end Sample

end
end ConformalQFT
