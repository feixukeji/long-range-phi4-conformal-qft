import ConformalPhi4.WardMovingParity
import ConformalPhi4.WardHoleReal

/-! The margin on L in the first row suffices for all anchors. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
open Volume Wick EndPoint
variable {X Y Z : Finset Blk} {K : Family A}
  (H : A.Critical g m) (hr : A.WickReady) (hu : UnitsSmall P ε)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (h₈ : X.card ≤ 8)
variable (hm : ModeReady P ε) (hy : y.lev = 0) (odd : Bool)
  {v : A.V y} (hv : RealData v.val)
open BMS.Reality (RealData)
open Initial
variable (E : Operators A g m C B k y)
  (hL : (4096:ℝ)^9 ≤ P.L)
variable (U : CoverUnits A g m k y)

def RegionSmall (P : Plan N) (B ε : ℝ) :=
  regionRate P B ε (scalingDimension ε) ≤ Abstract.rate P.L (scalingDimension ε) ∧
  regionRate P B ε (2*scalingDimension ε) ≤
    Abstract.rate P.L (scalingDimension ε)*Abstract.shell P.L (scalingDimension ε)

theorem region_small_eventually (hs : LargeScalar P) (B : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), RegionSmall P B ε := by
  have hL := zero_lt_one.trans P.L1
  have h (a : ℝ) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      regionRate P B ε (a*scalingDimension ε) ≤ (P.L:ℝ)^(-(a*scalingDimension ε)+Abstract.η) := by
    have hf : Continuous (fun ε => regionRate P B ε (a*scalingDimension ε)) := by
      unfold regionRate constantRate scalingDimension
      fun_prop (disch := first | positivity | exact hL.ne' | norm_num)
    have hg : Continuous (fun ε => (P.L:ℝ)^(-(a*scalingDimension ε)+Abstract.η)) := by
      unfold scalingDimension
      fun_prop (disch := first | positivity | exact hL.ne' | norm_num)
    have ht : regionRate P B 0 (a*scalingDimension 0) <
        (P.L:ℝ)^(-(a*scalingDimension 0)+Abstract.η) := by
      rw [regionRate,constantRate,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero,add_zero,
        ← mul_assoc,Real.rpow_add hL,mul_comm ((P.L:ℝ)^(-(a*scalingDimension 0)))]
      exact mul_lt_mul_of_pos_right hs (by positivity)
    exact eventually_nhdsWithin_of_eventually_nhds
      (((hf.tendsto 0).eventually_lt (hg.tendsto 0) ht).mono (fun _ h => h.le))
  filter_upwards [h 1,h 2] with ε h₁ h₂
  rw [one_mul] at h₁
  refine ⟨h₁,?_⟩
  unfold Abstract.rate Abstract.shell
  rw [← Real.rpow_add hL,show -scalingDimension ε+Abstract.η + -scalingDimension ε =
    -(2*scalingDimension ε)+Abstract.η by ring]
  exact h₂

namespace CoverUnits
open Anchored

include H hm hy hL in
theorem contraction (hs : RegionSmall P B ε) (v : RealAt A y) :
    let s := Abstract.shell P.L (scalingDimension ε)
    let r := Abstract.rate P.L (scalingDimension ε)
    let w := U.remainder E v.val
    RealData w.val ∧
    Anchored.size w ≤ r * Anchored.size v.val ∧
    A.combined w ≤ r * A.combined v.val ∧
    Anchored.size (Anchored.even w) ≤ r*s * Anchored.size (Anchored.even v.val) ∧
    A.combined (Anchored.even w) ≤ r*s * A.combined (Anchored.even v.val) := by
  intro s r w
  have h₀ : RealData v.val.val := v.property
  have h₁ := U.bounds H hm hy h₀ E hL (Or.inl rfl)
  have hr : RealData (Anchored.even v.val).val := by
    rw [even_apply]
    have hv : Anchored.flip v.val ∈ A.realSpace y := fun X φ => v.property X (-φ)
    exact (A.realSpace y).smul_mem _ ((A.realSpace y).add_mem v.property hv)
  have h₂ := U.bounds H hm hy hr E hL (Or.inr ⟨even_even _,rfl⟩)
  rw [U.even_rem H E] at h₂
  exact ⟨U.real_rem H E h₀,h₁.1.trans (mul_le_mul_of_nonneg_right hs.1 (apply_nonneg _ _)),
    h₁.2.trans (mul_le_mul_of_nonneg_right hs.1 (combined_nn _)),
    h₂.1.trans (mul_le_mul_of_nonneg_right hs.2 (apply_nonneg _ _)),
    h₂.2.trans (mul_le_mul_of_nonneg_right hs.2 (combined_nn _))⟩

include H hm hy in
theorem total_scalar (v : A.V y) (k : ℕ) :
    ∑ X ∈ Flow.sm P.L y, |A.movingCoeff g m k false v X| ≤
      movingPrice P * Anchored.size (Anchored.even v) := by
  have hs := (H.moving_price hm hy false k (Anchored.even v)).1
  refine le_trans (sum_le_sum fun X _ => ?_) hs
  rw [moving_even,radius,if_neg (by decide),one_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ P.L1.le)

end CoverUnits
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
