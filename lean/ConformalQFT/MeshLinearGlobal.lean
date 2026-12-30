import ConformalQFT.MeshLinearSum
import ConformalPhi4.BMS.LinearBound

/-! Sum the linear branches over their coarse supports. The fine-root
count enters the common contraction rate; the radius ratio occurs only
in the zero-field estimate. -/

namespace ConformalQFT.Lattice.Mesh.Linear
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Linear
open scoped ENNReal
open private BMS.Order.ratio_nine from ConformalPhi4.BMS.LinearBound

theorem sum_bound {σ n L M : ℕ} {hσ : 2 ≤ σ} {J T cmin G ε d c κ : ℝ}
    (hn : 9 ≤ n) (ho : Odd L) (hM : Odd M) (he : ε ∈ Ioc (0:ℝ) 1)
    (hd : d ∈ Ioc (0:ℝ) 1) (hc : 0 < cmin) (hcc : cmin ≤ c)
    (b : ℝ) (P : Measure Sm) (u : Input σ hσ) :
    let h := activityRadius c d
    let t := referenceRadius L ε
    let a := baseCost n J T cmin G * ENNReal.ofReal (delta L (scalingDimension ε))
    let F := branch M ho ε b P u
    (∀ Z, IsPoly L 1 Z → ∀ X ∈ fibre L Z, ContDiff ℝ n (F Z X) ∧
      polymerWeight L 0 Z * BMS.Order.fieldNorm n h κ (F Z X) ≤
        a * (polymerWeight L 0 X * BMS.Order.fieldNorm n h κ (u.R X)) ∧
      polymerWeight L 0 Z * BMS.Order.zeroFieldNorm n t (F Z X) ≤
        a * (polymerWeight L 0 X * star n h t κ (u.R X))) →
    let R := meshLinear M ho ε ((L:ℝ)^(-(2*scalingDimension ε))*b) P u
    let q := ENNReal.ofReal (constant n J T cmin G * (L:ℝ)^(-(1-ε)/2))
    (∀ Z, IsPoly L 1 Z → ContDiff ℝ n (R Z)) ∧
    BMS.Order.globalFieldNorm n L 1 0 h κ R ≤ q * BMS.Order.globalFieldNorm n L 0 0 h κ u.R ∧
    BMS.Order.globalZeroNorm n L 1 0 t R ≤ q * (BMS.Order.globalZeroNorm n L 0 0 t u.R +
      ENNReal.ofReal (((L:ℝ)/cmin)^n*d^(9/4:ℝ))*BMS.Order.globalFieldNorm n L 0 0 h κ u.R) := by
  intro h t a F hb R q
  have hR (Z) (hz : IsPoly L 1 Z) : R Z = fun φ => ∑ X ∈ fibre L Z, F Z X φ :=
    Linear.assemble ho hM hz ε b P u
  have hs (Z) (hz : IsPoly L 1 Z) (X) (hx : X ∈ fibre L Z) : ContDiff ℝ n (F Z X) :=
    (hb Z hz X hx).1
  have hq : q = a * ENNReal.ofReal (27*(L:ℝ)^3) := (rate ho).symm
  have hstar : polymerNorm L 0 0 (fun X => star n h t κ (u.R X)) ≤
      BMS.Order.globalZeroNorm n L 0 0 t u.R +
        ENNReal.ofReal (((L:ℝ)/cmin)^n*d^(9/4:ℝ))*BMS.Order.globalFieldNorm n L 0 0 h κ u.R := by
    let z := fun X => BMS.Order.zeroFieldNorm n t (u.R X)
    let f := fun X => BMS.Order.fieldNorm n h κ (u.R X)
    refine (polymerNorm_add_le L 0 0 z (fun X => ENNReal.ofReal ((t/h)^n) * f X)).trans ?_
    rw [polymerNorm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (BMS.Order.ratio_nine hn ho.pos he hd hc hcc)) zero_le)
  refine ⟨fun Z hz => ?_, ?_, le_trans ?_ (mul_le_mul_of_nonneg_left hstar zero_le)⟩
  · rw [hR Z hz]
    exact ContDiff.sum (hs Z hz)
  · rw [hq, mul_assoc a]
    refine BMS.Order.Linear.global ho fun Z hz => ?_
    rw [hR Z hz]
    refine (mul_le_mul_of_nonneg_left (BMS.Order.Linear.field_sum _ _ (hs Z hz) h κ) zero_le).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun X hx => (hb Z hz X hx).2.1
  · rw [hq, mul_assoc a]
    refine BMS.Order.Linear.global ho fun Z hz => ?_
    rw [hR Z hz]
    refine (mul_le_mul_of_nonneg_left (BMS.Order.Fluct.jet_sum _ _ (hs Z hz) t 0) zero_le).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun X hx => (hb Z hz X hx).2.2

end ConformalQFT.Lattice.Mesh.Linear
