import ConformalPhi4.WardProbeIntegral

/-! The same error constant for all observation points and all
four coefficients on bounded regions. -/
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
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)
variable {u v z : Data A} (hX : IsPoly P.L 0 X)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
open Wick FluctuationLaw
variable (hx : Δ₀ ∈ X) (p : Option Power)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
variable {b₀ : ℕ} (hB : X.card ≤ b₀) (hj : Located X (f ∘ euclid))
  (hm : mass (f ∘ euclid) ≤ T)

include G hX hB in
lemma Context.uncovered_bound (n : ℕ) :
    ‖uncoveredRatio A g m n X‖ ≤ 2^b₀ * 2^b₀ := by
  have hc := cover_poly P.odd hX
  obtain ⟨_,h⟩ := A.local_est.uncovered_bounds P.κp.le A.alpha_nonneg P.odd A.S.pos
    (F.critical.couplings F.small.1.1 n) hc X
  have hb : (cover P.L X).card ≤ b₀ := card_image_le.trans hB
  have hz := (G.links.input.bound (n+1)) (nextRegion P.L X)
    (isPoly_blockAtLayer P.odd.pos hc (j := 0)).2
  unfold uncoveredRatio
  rw [norm_mul]
  refine mul_le_mul ?_ (hz.trans (pow_le_pow_right₀ one_le_two (card_image_le.trans hb)))
    (norm_nonneg _) (by positivity)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  exact (value_le_zero _ _).trans ((h 0).2.trans (pow_le_pow_right₀ (by norm_num) hb))

def bareCap (P : Plan N) (k : ℕ) :=
  Fill.unitPrice ((P.L:ℝ)^5) 1 k * max 1 (wickCap P)

lemma bareCap_le (P : Plan N) (hB : X.card ≤ b₀) :
    fillPrice P X * barePrice P p ≤ bareCap P b₀ := by
  refine mul_le_mul (Fill.price_mono (one_le_pow₀ P.L1.le) zero_le_one hB) ?_
    (barePrice_pos P p).le (by
      have := zero_lt_one.trans P.L1
      unfold Fill.unitPrice; positivity)
  cases p with
  | none => exact le_max_left _ _
  | some j =>
    exact (show readPrice P j ≤ 2*readPrice P j by linarith [readPrice_pos P j]).trans
      ((wickCap_le P _).trans (le_max_right _ _))

lemma density_mono (D : DCutoff) (U : PairPlan P) (M T : ℝ) (hB : X.card ≤ b₀) :
    densityPrice D U T M X.card ≤ densityPrice D U T M b₀ := by
  have := momentPrice_pos D U M
  have := Joint.factorCost_pos N.K₁ T
  have := couplingPrice_pos P
  unfold densityPrice fieldPrice
  gcongr <;> norm_num

def uniformPrice (D : DCutoff) (U : PairPlan P) (T M : ℝ) (r k : ℕ) :=
  comparePrice D U T M r (bareCap P k) (attachRate P * bareCap P k) +
    densityPrice D U T M k * (2^k*2^k)

include G hX hf hr hS hx hB hj hm in
theorem Context.region_prediction (n : ℕ) :
    |finalValue A g m n 1 (f ∘ euclid) (translate A (offset A n f) (F.fullProbe X n p)) -
      prediction A f n p * (uncoveredRatio A g m n X).re| ≤
        uniformPrice D U T M r b₀ * ε^(1/2:ℝ) := by
  let e := F.bareProbe X n p
  let t := tiltedIntegral A (f ∘ euclid) X (translate A (offset A n f) e)
  let s := uncoveredRatio A g m n X
  let z := prediction A f n p
  have h := (strip_probe (F := F) hX hx p n).mono (bareCap_le p P hB)
  have hp := G.compare_region hj hm hf hr hS n h.full
    (mul_nonneg (attachRate_pos P).le h.full.nn) h.error h.off
  have hi := G.integral_error hX hf hx p n hj hm
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have he : ε ≤ ε^(1/2:ℝ) := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num))
  have hf' := fieldPrice_nn P b₀
  have ht := momentPrice_pos D U M
  have hc := Joint.factorCost_pos N.K₁ T
  rw [uniformPrice,add_mul]
  refine (abs_sub_le _ (t*s).re _).trans (add_le_add hp ?_)
  change |(t*s).re - z*s.re| ≤ _
  rw [← Complex.re_ofReal_mul,← Complex.sub_re,← sub_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,mul_right_comm (densityPrice D U T M b₀)]
  have hnn : 0 ≤ densityPrice D U T M b₀ := by unfold densityPrice; positivity
  exact mul_le_mul (hi.trans (mul_le_mul (density_mono D U M T hB) he hε.le hnn))
    (G.uncovered_bound hX hB n) (norm_nonneg _) (by positivity)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
