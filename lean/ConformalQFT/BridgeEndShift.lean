import ConformalQFT.BridgeEndRoots

/-! Evaluation at a finite periodic shift. The first six Taylor terms
use the zero-field root, and the sixth-order error uses the large-field
root with the inverse sixth power of the direction radius. -/
namespace ConformalQFT.Lattice.Bridge.End
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Room Direction reg rootSum rootPrice jetFactor jetFactor_pos
  bulkConstant zeroCost jetCost)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
set_option Elab.async false
attribute [local instance high] endEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
    {a : ℕ} [NeZero a] (ha : 29 ≤ a) (h : A.S.rg.size y ≤ 1) {K : Activities a}

include ha h in
lemma shifted (room : Room A) (hk : Uniform A K) (he : Aligned A y J.D.cov.C K)
    {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) {ψ : Sm}
    (hd : Direction B (univ : Finset (Volume.Site a)) ψ)
    (hr : ∀ X : Finset (Volume.Site a), reg P.κ X ψ ≤ C) (x : Volume.Site a) :
    rootSum 2 (fun X => ‖K X ψ‖) x ≤ rootPrice P B C * ε^2 := by
  have ht : 1 ≤ A.S.rg.t := Real.one_le_rpow P.L1.le
    (show (0:ℝ) ≤ (3+ε)/4 by linarith [A.small.pos])
  have hh := ht.trans room.radii
  let w := jetCost A.S.rg.h P.κ K
  let z := fun X => (zeroCost A.S.rg.t X (K X)).toReal
  let u := 6 * jetFactor B
  let v := jetFactor B * C * A.S.rg.h⁻¹^6
  have hu : 0 ≤ u := mul_nonneg (by norm_num) (jetFactor_pos hB).le
  have hv : 0 ≤ v := mul_nonneg (mul_nonneg (jetFactor_pos hB).le hC) (by positivity)
  have hx (X) : ‖K X ψ‖ ≤ u * z X + v * w X := by
    rw [show u * z X = 6 * (jetFactor B * z X) from mul_assoc ..]
    refine Volume.shift_eval hh P.κp.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hC hB
      (hd.subset (subset_univ X)) (hr X) (hk.2.2.2.1 X) ?_
    intro f hf
    have hf' : Direction A.S.rg.t X f := ⟨hf.1,fun i hi => (hf.2 _ hi).trans ht⟩
    exact (ENNReal.ofReal_le_iff_le_toReal (zero_finite A room hk X)).mp
      (le_iSup_of_le f (le_iSup_of_le hf' le_rfl))
  have hl : (2:ℝ) ≤ (P.L:ℝ)^5 := by
    have h₂ : (2:ℝ) ≤ P.L := by linarith [P.large]
    exact h₂.trans (le_self_pow₀ P.L1.le (by decide))
  obtain ⟨hf,hz⟩ := roots A J y ha h room hk he
  have h₀ := (hz.weaken zero_le_two hl).bound x
  have h₁ := (hf.weaken zero_le_two hl).bound x
  refine le_trans (b := u * rootSum 2 z x + v * rootSum 2 w x) ?_
    ((add_le_add (mul_le_mul_of_nonneg_left h₀ hu) (mul_le_mul_of_nonneg_left h₁ hv)).trans ?_)
  · unfold rootSum
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    exact (mul_le_mul_of_nonneg_left (hx X) (by positivity : 0 ≤ (2:ℝ)^X.card)).trans_eq (by ring)
  unfold u v rootPrice
  have hi := mul_le_mul_of_nonneg_left (Volume.invSix A) (mul_nonneg
    (mul_nonneg (jetFactor_pos hB).le hC) (Volume.bulkConstant_pos P).le)
  linarith only [hi]

end
end ConformalQFT.Lattice.Bridge.End
