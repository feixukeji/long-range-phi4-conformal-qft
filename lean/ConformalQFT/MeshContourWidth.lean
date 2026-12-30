import ConformalQFT.MeshContourP
import ConformalPhi4.BMS.ContoursData

/-! The joint and fluctuation radii for the mesh interpolation. The
regulator absorbs the fifteenth power in the pointwise block bound. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
  BMS.Order.Interpolation BMS.Order.Extract
open scoped ENNReal ContDiff

variable {M n σ L : ℕ} {hσ : 2 ≤ σ} {g m z : ℂ} {A B d b b' ε κ κ' J c r : ℝ}

theorem widths (hB : 1 ≤ B) (hc : 0 < c) (hL : 1 ≤ L) (hd : d ∈ Ioc (0:ℝ) 1)
    (he : ε ∈ Ioc (0:ℝ) 1) (hh : c ≤ BMS.Order.Stability.cap n B)
    (hsmall : d*(L:ℝ)^4 ≤ BMS.Order.Stability.cap n B ^ 4) (star : Bool) :
    Width n B d (slope star d) (width star L ε c d) (d ^ tilt star) ∧
      slope star d * width star L ε c d ≤ L := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  obtain ⟨hd₀, hd₁⟩ := hd
  have h₀ := (le_mul_of_one_le_right hd₀.le (one_le_pow₀ hl)).trans hsmall
  have hp : 0 < activityRadius c d := mul_pos hc (Real.rpow_pos_of_pos hd₀ _)
  have h₄ : d * (activityRadius c d)^4 ≤ BMS.Order.Stability.cap n B ^ 4 := by
    rw [BMS.Order.radius_fourth hd₀]
    exact pow_le_pow_left₀ hc.le hh _
  obtain ⟨ht, ht'⟩ := BMS.Order.reference_bounds hL he
  unfold BMS.Order.Stability.cap at h₀ h₄ hsmall
  rw [max_eq_right hB] at h₀ h₄ hsmall
  cases star
  · simp only [BMS.Order.Interpolation.slope, width, tilt, Bool.false_eq_true, if_false]
    refine ⟨⟨hB, hd₀, h₀, hp, h₄, by positivity, Real.rpow_le_one hd₀.le hd₁ (by norm_num),
      by positivity, ?_, ?_⟩, ?_⟩
    · rw [div_le_iff₀ (by positivity), ← Real.rpow_mul_natCast hd₀.le, ← Real.rpow_add hd₀]
      norm_num
    · rw [div_le_iff₀ (by positivity), ← Real.rpow_mul_natCast hd₀.le,
        ← Real.rpow_mul_natCast hd₀.le, ← Real.rpow_add hd₀]
      exact Real.rpow_le_rpow_of_exponent_ge hd₀ hd₁ (by norm_num)
    · rw [activityRadius, mul_left_comm, ← Real.rpow_add hd₀, add_neg_cancel, Real.rpow_zero, mul_one]
      exact hh.trans ((BMS.Order.Stability.cap_bounds n B).2.trans hl)
  · simp only [BMS.Order.Interpolation.slope, width, tilt, if_true, one_mul]
    refine ⟨⟨hB, hd₀, h₀, ht, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' _) hd₀.le).trans
      hsmall, one_pos, le_rfl, by positivity, ?_, ?_⟩, ht'⟩
    · rw [one_pow, div_one]
      exact (Real.rpow_one d).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hd₀ hd₁ (by norm_num))
    · rw [← Real.rpow_mul_natCast hd₀.le]
      norm_num

theorem single_bound (hM : Odd M) (hn : 1 ≤ n) (hs : 4 ≤ σ) (ha : 0 < A) (hL : 1 ≤ L)
    (he : ε ∈ Ioc (0:ℝ) 1) (hk : 0 < κ) (hJ : 0 < J) (hj : RegCost σ L κ κ' J) (star : Bool)
    (W : Width n B d (slope star d) (width star L ε c d) (d ^ tilt star))
    (hw : slope star d * width star L ε c d ≤ L) (G : Couplings B A d b b' g m)
    (hr : 0 < r) (hz : ‖z‖ * d ^ tilt star ≤ r) (l : Blk) :
    BMS.Order.Fluct.size star n (width star L ε c d) κ (fluctuationStrength L ε κ')
      (Mesh.single (hσ := hσ) (x := l) M g m b b' z) ≤ ENNReal.ofReal (pFee n B A * J * powers r) := by
  apply size_le
  intro ζ φ
  let Z := (L:ℝ) + directionNorm σ hσ {l} ζ
  have hl : (L:ℝ) ≤ Z := le_add_of_nonneg_right (apply_nonneg _ _)
  have hZ : 1 ≤ Z := (by exact_mod_cast hL : 1 ≤ (L:ℝ)).trans hl
  have heval : slope star d ^ 4 = d ∨ BMS.Order.Fluct.evalAt star φ = 0 := by
    cases star
    · left
      simp only [BMS.Order.Interpolation.slope, Bool.false_eq_true, if_false,
        ← Real.rpow_mul_natCast W.dp.le]
      norm_num
    · exact Or.inr rfl
  have hpoint := Contour.single_point hM hn hs W ha G ζ _ hZ
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hw.trans hl) heval hr hz
  let α := fluctuationStrength L ε κ'
  have hreg : fluctReg κ α ζ ≤ BMS.Order.Fluct.reg star κ α ζ φ := by
    cases star
    · exact le_mul_of_one_le_left (by unfold fluctReg largeReg; positivity)
        (one_le_mul_of_one_le_of_one_le (large_one hk _) (large_one hk _))
    · exact le_rfl
  refine hpoint.jet.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcost := (hj he ζ).trans (mul_le_mul_of_nonneg_left hreg hJ.le)
  exact (mul_le_mul_of_nonneg_left hcost (mul_pos (pFee_pos n W.big ha) (powers_pos hr)).le).trans_eq
    (by ring)

end ConformalQFT.Lattice.Mesh.Contour
