import ConformalPhi4.UV.Prefix.Shift

/-! 末端有限场平移后，过一个根的全部活动度仍为 O(ε²)。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Flow.FC.UV Tiling BMS JetN Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε} {n : ℕ} {ψ : Sm}

omit [NeZero a] in
lemma invSix (A : D.Dynamics P ε) :
    A.S.rg.h⁻¹^6 * ε^(1/2:ℝ) ≤ (P.c⁻¹^6 * P.A^(3/2:ℝ)) * ε^2 := by
  have h := A.S.pos
  have ht := A.S.small.range.1
  change (P.c * D.center P.L ε ^ (-(1/4):ℝ))⁻¹^6 * ε^(1/2:ℝ) ≤ _
  rw [Real.rpow_neg h.le,mul_inv,inv_inv,mul_pow,← Real.rpow_mul_natCast h.le,
    show (1/4:ℝ)*↑(6:ℕ) = 3/2 by norm_num]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.le A.S.range.2 (by norm_num : (0:ℝ) ≤ 3/2))
      (by positivity : 0 ≤ P.c⁻¹^6)) (by positivity : 0 ≤ ε^(1/2:ℝ))).trans_eq ?_
  rw [Real.mul_rpow P.Ap.le ht.le,← mul_assoc,mul_assoc,← Real.rpow_add ht]
  norm_num [Real.rpow_two]

def rootPrice (P : Plan N) (B C : ℝ) :=
  6 * jetFactor B * bulkConstant P +
    jetFactor B * C * bulkConstant P * (P.c⁻¹^6 * P.A^(3/2:ℝ))

omit [NeZero a] in
lemma rootPrice_nn (P : Plan N) (hB : 1 ≤ B) (hC : 0 ≤ C) : 0 ≤ rootPrice P B C := by
  have := jetFactor_pos hB
  have := bulkConstant_pos P
  have := P.Ap
  unfold rootPrice
  positivity

local instance (priority := high) rootShiftEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable [NeZero P.L]

lemma root_shift (room : Room A) (hc : Through A g m n) (ha : 29 ≤ a)
    (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hd : Direction B (univ : Finset (Site a)) ψ)
    (hr : ∀ X : Finset (Site a), reg P.κ X ψ ≤ C) (x : Site a) :
    rootSum 2 (fun X => ‖torusK A g m n a X ψ‖) x ≤ rootPrice P B C * ε^2 := by
  have ht : 1 ≤ A.S.rg.t := Real.one_le_rpow P.L1.le
    (show (0:ℝ) ≤ (3+ε)/4 by linarith [A.small.pos])
  have hh := ht.trans room.radii
  let t := jetFactor B
  let u := 6*t
  let v := t*C*A.S.rg.h⁻¹^6
  have hu : 0 ≤ u := mul_nonneg (by norm_num) (jetFactor_pos hB).le
  have hv : 0 ≤ v := mul_nonneg (mul_nonneg (jetFactor_pos hB).le hC) (by positivity)
  have hx (X) : ‖torusK A g m n a X ψ‖ ≤
      u * starCost a A g m n X + v * bulkCost a A g m n X := by
    obtain ⟨hj,hf⟩ := (torusK_uniform_through room hc ha).1 X
    rw [show u * _ = 6 * (t * starCost a A g m n X) from mul_assoc ..]
    refine shift_eval hh P.κp.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hC hB
      (hd.subset (subset_univ X)) (hr X) hj ?_
    intro f h
    have he := ne_top_of_le_ne_top hf (zeroCost_le room.radii X _ _)
    have hf' : Direction A.S.rg.t X f := ⟨h.1,fun i hi => (h.2 _ hi).trans ht⟩
    exact (ENNReal.ofReal_le_iff_le_toReal he).mp (le_iSup_of_le f (le_iSup_of_le hf' le_rfl))
  have hl : (2:ℝ) ≤ (P.L:ℝ)^5 := by
    have h : (2:ℝ) ≤ P.L := by linarith [P.large]
    exact h.trans (le_self_pow₀ P.L1.le (by decide))
  obtain ⟨hf,hz⟩ := torusK_bounds_through room hc ha
  have h₀ := (hz.weaken zero_le_two hl).bound x
  have h₁ := (hf.weaken zero_le_two hl).bound x
  refine le_trans (b := u * rootSum 2 (starCost a A g m n) x +
    v * rootSum 2 (bulkCost a A g m n) x) ?_
    ((add_le_add (mul_le_mul_of_nonneg_left h₀ hu) (mul_le_mul_of_nonneg_left h₁ hv)).trans ?_)
  · unfold rootSum
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    exact (mul_le_mul_of_nonneg_left (hx X) (by positivity : 0 ≤ (2:ℝ)^X.card)).trans_eq (by ring)
  · unfold u v t rootPrice
    have he := mul_le_mul_of_nonneg_left (invSix A) (mul_nonneg
      (mul_nonneg (jetFactor_pos hB).le hC) (bulkConstant_pos P).le)
    linarith only [he]

end
end ConformalPhi4.Volume
