import ConformalQFT.MeshContourQ

/-! Global quadratic bounds on the joint and fluctuation contours.
The field regulator absorbs the local polynomial cost before the sum
over one- and two-block supports. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Interpolation
open scoped ENNReal ContDiff

variable {M n σ L : ℕ} {hσ : 2 ≤ σ} {g m z : ℂ} {A B d b b' ε κ κ' K J c r : ℝ}

lemma quartic_zero {X : Finset Blk} {Y : Finset Site} (hM : Odd M) :
    quartic M Y (0 : BMS.Field σ hσ X) = 0 := by
  unfold quartic
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Finset.sum_eq_zero, zero_div]
  intro a ha
  have hz := sampleValue_smul hM 0 (0 : BMS.Field σ hσ X) x (Finset.mem_sdiff.mp ha).1
  rw [zero_smul, zero_mul] at hz
  change sampleValue M (0 : BMS.Field σ hσ X) x a ^ 4 = 0
  rw [hz, zero_pow (by decide : 4 ≠ 0)]

private lemma select_endpoint {X : Finset Blk} (hM : Odd M) (hd : 0 < d) (star : Bool)
    (ζ φ : BMS.Field σ hσ X) :
    ∃ ξ, (ξ = ζ + BMS.Order.Fluct.evalAt star φ ∨ ξ = BMS.Order.Fluct.evalAt star φ) ∧
      slope star d ^ 4 * quartic M ∅ ξ ≤ d * quartic M ∅ (ζ + BMS.Order.Fluct.evalAt star φ) ∧
      slope star d ^ 4 * quartic M ∅ ξ ≤ d * quartic M ∅ (BMS.Order.Fluct.evalAt star φ) ∧
      (star = true → ξ = 0) := by
  cases star
  · have hs : slope false d ^ 4 = d := by
      simp only [BMS.Order.Interpolation.slope, Bool.false_eq_true, if_false,
        ← Real.rpow_mul_natCast hd.le]
      norm_num
    rw [hs]
    rcases le_total (d * quartic M ∅ (ζ+φ)) (d * quartic M ∅ φ) with h | h
    · exact ⟨ζ+φ, Or.inl rfl, le_rfl, h, by simp⟩
    · exact ⟨φ, Or.inr rfl, h, le_rfl, by simp⟩
  · simp only [BMS.Order.Fluct.evalAt, if_true]
    refine ⟨0, Or.inr rfl, ?_, ?_, fun _ => rfl⟩
    · rw [quartic_zero hM, mul_zero]
      unfold quartic
      positivity
    · rw [quartic_zero hM, mul_zero, mul_zero]

theorem quad_bound (hM : Odd M) (hs : 4 ≤ σ) (hL : 1 ≤ L) (he : ε ∈ Ioc (0:ℝ) 1)
    (hk : 0 < κ) (hJ : 0 < J) (hj : RegCost σ L κ κ' J) (hK : 0 < K) (H : sixth σ hσ K κ)
    (star : Bool) (W : Width n B d (slope star d) (width star L ε c d) (d ^ tilt star))
    (hw : slope star d * width star L ε c d ≤ L) (G : Couplings B A d b b' g m)
    {w : Kernels} (hw' : KernelBound M B w) {D : Site → ℝ} (hc : Mesh.CovBound M B D)
    (hr : 0 < r) (hz : ‖z‖ * d ^ tilt star ≤ r) :
    polymerNorm L 0 0 (fun X => BMS.Order.Fluct.size star n (width star L ε c d) κ
      (fluctuationStrength L ε κ') (quad (hσ := hσ) (X := X) M L g m D w b b' z)) ≤
      ENNReal.ofReal (QEstimate.total L 0 (meshFee n B K * J) * powers r) := by
  have hf := meshFee_pos n W.big hK
  have hp := powers_pos hr
  refine QEstimate.global_le hL 0 0 _ (mul_pos hf hJ) hp ?_ ?_
  · intro X hX hx
    apply size_le
    intro ζ φ
    obtain ⟨ξ, hξ, h₁, h₂, h₀⟩ := select_endpoint hM W.dp star ζ φ
    let Z := (L:ℝ) + directionNorm σ hσ X ζ
    have hl : (L:ℝ) ≤ Z := le_add_of_nonneg_right (apply_nonneg _ _)
    have hZ : 1 ≤ Z := (by exact_mod_cast hL : 1 ≤ (L:ℝ)).trans hl
    have hpoint := Contour.activity_point hM hs W G hL hX hx hK H hw' hc ζ _ ξ hZ
      (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hw.trans hl) hξ h₁ h₂ hr hz
    have hreg := reg_le hk (fluctuationStrength L ε κ') star ζ φ ξ hξ h₀
    have hg : 0 ≤ largeReg κ ξ := (Real.exp_pos _).le
    have hcost := (mul_le_mul_of_nonneg_right (hj he ζ) hg).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hreg hJ.le))
    refine hpoint.jet.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc (_ * powers r)]
    exact (mul_le_mul_of_nonneg_left hcost (mul_pos hf hp).le).trans_eq (by ring)
  · intro X hx
    have hz' : quad (hσ := hσ) (X := X) M L g m D w b b' z = fun _ _ => 0 := by
      funext ζ ψ
      simp [quad, meshQ_large hx]
    rw [hz']
    cases star <;> simp [BMS.Order.Fluct.size, BMS.Order.fluctNorm, BMS.Order.jointNorm,
      BMS.Order.zeroFieldNorm, QEstimate.jet_zero]

end ConformalQFT.Lattice.Mesh.Contour
