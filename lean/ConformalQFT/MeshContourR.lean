import ConformalQFT.MeshStep
import ConformalPhi4.BMS.ContoursSize

/-! The translated remainder on the two interpolation contours. At the
reference radius the Taylor estimate gains two powers of the coupling
before the polymer sum is taken. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Interpolation
open scoped ENNReal ContDiff

private lemma joint_shift {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {κ α : ℝ}
    (hk : 0 < κ) (ha : 0 ≤ α) (n : ℕ) (h : ℝ) (R : BMS.Field σ hσ X → ℂ) :
    BMS.Order.jointNorm n h κ α (fun ζ φ => R (ζ+φ)) ≤ BMS.Order.fieldNorm n h κ R := by
  refine iSup_le fun ζ => iSup_le fun φ => ?_
  have hfl : 1 ≤ fluctReg κ α ζ := one_le_mul_of_one_le_of_one_le (large_one hk ζ)
    (Real.one_le_exp (mul_nonneg ha (CubeSobolev.mass_nn ζ)))
  have hreg : largeReg κ (ζ+φ) ≤ jointReg κ α ζ φ := by
    rw [jointReg, mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos _).le
      (one_le_mul_of_one_le_of_one_le (large_one hk φ) hfl)
  simp only [BMS.Order.fieldJet, iteratedFDeriv_comp_add_left]
  exact (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hreg) _).trans
    (le_iSup (fun ψ => BMS.Order.fieldJet n h R ψ / ENNReal.ofReal (largeReg κ ψ)) (ζ+φ))

theorem remainder_bound (n σ : ℕ) (hs : 4 ≤ σ) {κ κ' : ℝ} (hk : 0 < κ) (hk' : κ' ∈ Ioc 0 κ) :
    ∃ C > (0:ℝ), ∀ {L : ℕ}, 1 ≤ L → ∀ {ε d c A η : ℝ}, 0 < ε → 0 < d → 0 < c → 0 < A →
    (referenceRadius L ε / activityRadius c d)^n ≤ d^2 →
    ∀ u : Input σ ((by decide : 2 ≤ 4).trans hs),
      (∀ X, IsPoly L 0 X → ∃ K : BMS.Order.Activity n σ ((by decide : 2 ≤ 4).trans hs) X, K.toFun = u.R X) →
      BMS.Order.globalFieldNorm n L 0 0 (activityRadius c d) κ u.R ≤ ENNReal.ofReal (A*d^(3/4-η)) →
      BMS.Order.globalZeroNorm n L 0 0 (referenceRadius L ε) u.R ≤ ENNReal.ofReal (A*d^(11/4-η)) →
      ∀ star : Bool, polymerNorm L 0 0 (fun X => BMS.Order.Fluct.size star n (width star L ε c d) κ
        (fluctuationStrength L ε κ') (fun ζ φ => u.R X (ζ+φ))) ≤
          ENNReal.ofReal ((A+C*(2*A))*d^degree star η) := by
  obtain ⟨C, hC, ht⟩ := BMS.Order.taylor_fluctuation_pointwise n σ hs hk hk'
  refine ⟨C, hC, ?_⟩
  intro L hL ε d c A η he hd hc hA hr u hreg hf hg star
  let h := activityRadius c d
  let t := referenceRadius L ε
  let α := fluctuationStrength L ε κ'
  let f := fun X => BMS.Order.fieldNorm n h κ (u.R X)
  let g := fun X => BMS.Order.zeroFieldNorm n t (u.R X)
  change polymerNorm L 0 0 f ≤ ENNReal.ofReal (A*d^(3/4-η)) at hf
  change polymerNorm L 0 0 g ≤ ENNReal.ofReal (A*d^(11/4-η)) at hg
  cases star
  · have ha : 0 ≤ α := mul_nonneg hk'.1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine (polymerNorm_mono_poly (v := f) (fun X _ => joint_shift hk ha n h (u.R X))).trans
      (hf.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · let a := ENNReal.ofReal ((t/h)^n)
    let v := fun X => a * f X
    have hh : 0 < h := by unfold h activityRadius; positivity
    refine le_trans (b := polymerNorm L 0 0 (fun X => ENNReal.ofReal C * (g+v) X))
      (polymerNorm_mono_poly ?_) ?_
    · intro X hX
      have hf' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_polymerNorm hL le_rfl hX f).trans hf)
      have hg' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_polymerNorm hL le_rfl hX g).trans hg)
      have hfin : g X + a*f X ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hg', ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf'⟩
      obtain ⟨K, hK⟩ := hreg X hX
      have hj := ht hL he K hh
      rw [hK] at hj
      refine iSup_le fun ζ => ?_
      have hp : 0 < fluctReg κ α ζ := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
      change BMS.Order.fieldJet n t (fun ψ => u.R X (ζ+ψ)) 0 ≤ _
      simp only [BMS.Order.fieldJet, iteratedFDeriv_comp_add_left, add_zero]
      refine (hj hfin ζ).trans_eq ?_
      rw [ENNReal.ofReal_mul hC.le, mul_right_comm]
      rfl
    rw [polymerNorm_mul]
    refine (mul_le_mul_of_nonneg_left (polymerNorm_add_le ..) zero_le).trans ?_
    unfold v
    rw [polymerNorm_mul]
    refine (mul_le_mul_of_nonneg_left (add_le_add hg
      (mul_le_mul (ENNReal.ofReal_le_ofReal hr) hf zero_le zero_le)) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hC.le]
    apply ENNReal.ofReal_le_ofReal
    have hpow : d^2 * (A*d^(3/4-η)) = A*d^(11/4-η) := by
      rw [mul_left_comm, ← Real.rpow_two, ← Real.rpow_add hd]
      congr 2
      ring
    rw [hpow, degree, if_pos rfl]
    linarith only [show 0 ≤ A*d^(11/4-η) by positivity]

end ConformalQFT.Lattice.Mesh.Contour
