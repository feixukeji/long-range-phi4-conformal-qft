import ConformalPhi4.WardPairActual

/-! Keep the mixed norm on the second insertion and use the large
field norm for the first. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg

namespace PairPlan
variable {U : PairPlan P} (R : U.Ready D ε) (H : A.Critical g m)
  (hk : Input A P.κ B k) {l : Family A} {B' : Finset Blk}
  (hl : Input A P.κ B' l) {j : E3 → ℝ} (hj : Ward1.BC j)
  {t : ℝ} (ht : mass j ≤ t)

lemma mixed_le (hm : ModeReady P ε) (v : Data A) : mixed A 0 P.κ v ≤ large A 0 0 P.κ v := by
  have he := A.S.small.range.1
  have he' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ : ε^2 ≤ 1 := pow_le_one₀ he.le he'
  have ht : A.S.rg.t ≤ A.S.rg.h := by
    by_contra! hgt
    exact (A.S.ratio.trans (hm.2.trans h₀)).not_gt
      (one_lt_pow₀ ((one_lt_div A.radius_pos).mpr hgt) (by decide))
  refine max_le ?_ (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr h₀))
  unfold star large globalZeroNorm globalFieldNorm
  refine polymerNorm_mono_poly fun X _ => ?_
  have hv := le_iSup (f := fun φ => fieldJet A.S.rg.h (v X) φ / ENNReal.ofReal (largeReg P.κ φ)) 0
  rw [BMS.Projection.zero_reg,ENNReal.ofReal_one,div_one] at hv
  refine le_trans ?_ hv
  unfold zeroFieldNorm fieldJet activityJet
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans A.ref_one) ht i) (Nat.cast_nonneg i.factorial))) zero_le

lemma charge_le (U : PairPlan P) (hm : ModeReady P ε) (v : Family A) :
    U.charge A v ≤ ENNReal.ofReal (U.src.K₂*2) * mixed A 0 P.κ (values v) := by
  have hf : large A 0 0 (2*P.κ) (values v) ≤ large A 0 0 P.κ (values v) := large_double (.inl rfl)
  rw [charge,ENNReal.ofReal_mul U.src.kp.le,ENNReal.ofReal_ofNat,mul_assoc,two_mul (mixed A 0 P.κ (values v))]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _)
    ((mul_le_mul (ENNReal.ofReal_le_ofReal (A.S.ratio.trans hm.2)) hf zero_le zero_le).trans
      (le_max_right _ _))) zero_le

lemma combine (U : PairPlan P) (hm : ModeReady P ε) (t : ℝ) (k l : Family A) :
    ENNReal.ofReal (U.rate t) * U.charge A k * U.charge A l ≤
      ENNReal.ofReal (U.cost t) * large A 0 0 P.κ (values k) * mixed A 0 P.κ (values l) := by
  have ha := (U.charge_le (A := A) hm k).trans (mul_le_mul_of_nonneg_left (mixed_le hm _) zero_le)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ha zero_le) (U.charge_le hm l)
    zero_le zero_le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (le_max_right (U.rate t) (U.rate t * (U.src.K₂*2)^2))) zero_le) zero_le)
  rw [ENNReal.ofReal_mul (U.rate_pos _).le,pow_two,ENNReal.ofReal_mul
    (mul_nonneg U.src.kp.le zero_le_two)]
  ac_rfl

include R H hk hl hj ht in
theorem Ready.both (n : ℕ) :
    let W := merge A g m n j (values k) (values l)
    let a := ENNReal.ofReal (U.cost t)
    AtMark A 1 (cover P.L B ∪ cover P.L B') W ∧
    large A 1 11 P.κ W ≤ a * large A 0 0 P.κ (values k) * large A 0 0 P.κ (values l) ∧
    max (star A 1 11 W) (ENNReal.ofReal (ε^2) * large A 1 11 P.κ W) ≤
      a * large A 0 0 P.κ (values k) * mixed A 0 P.κ (values l) := by
  intro W a
  obtain ⟨hs,hf,ht'⟩ := R.pinned H hk hl hj ht n
  have he : ENNReal.ofReal (U.rate t) ≤ a := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have h := hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he zero_le) zero_le)
  refine ⟨hs,h,max_le (ht'.trans (U.combine R.mode t k l)) ?_⟩
  refine (mul_le_mul_of_nonneg_left h zero_le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le

end PairPlan
end
end ConformalPhi4.Volume
