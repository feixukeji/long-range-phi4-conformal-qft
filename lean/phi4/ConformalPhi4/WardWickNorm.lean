import ConformalPhi4.WardWickBudget

/-! Both derivative radii for the one-block Wick input. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}
open Projection Spatial
variable {z : E3} (x : X) (hz : z ∈ cube x.val.pos) (j : Power)
  (B : TraceBound σ hσ X) {Z : Finset Blk} (ho : Odd L)
  (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
local notation "VX" => Field σ hσ X
variable {K₀ Kv CL A κ' c G gbar p : ℝ} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 < κ') (hg : 0 < gbar) (hc : 0 < c)
  (hl : 0 < L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)
  {g m : ℂ} (hgm : InCouplingRange A gbar (1/6) g m)

lemma star_stable {V : VX → ℂ}
    (hs : StablePotential h t gbar (blockRegion X) V) (φ : VX) :
    fieldJet t (fun ψ => Complex.exp (-V ψ)) φ ≤ (2:ℝ≥0∞)^X.card :=
  (hs φ).2.trans (pow_le_pow_right₀ (by norm_num) (card_filter_le _ _))

include hz B H hk hg hc hl hx h8 in
theorem norm_weight {V : VX → ℂ} (hv : Regular V)
    (hs : StablePotential (activityRadius c gbar) (referenceRadius L e) gbar (blockRegion X) V)
    (v : ℝ) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let w := fun φ => poly x z j v φ * Complex.exp (-V φ)
    fieldNorm h κ w ≤ ENNReal.ofReal (growth c G j.degree) * 2^X.card * j.cost v h ∧
    zeroFieldNorm t w ≤ j.cost v t * 2^X.card := by
  intro h t w
  have hh : 0 < h := mul_pos hc (Real.rpow_pos_of_pos hg _)
  have ht : 0 < t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hl) _
  have hr := regular x hz j B v
  exact ⟨fieldNorm_le_of_jet (power_stable_reg H hk hg hx h8 hc j.degree_le hr hv hs
      (budget x hz j B v hh)),
    (fieldJet_mul_le hr hv.neg.exp ht.le 0).trans
      (mul_le_mul (budget x hz j B v ht).zero (star_stable hs 0) zero_le zero_le)⟩

include hz B H hk hg hc hl hx h8 hgm in
theorem mark_norm :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let v := (D.C : E3 → ℝ) 0
    let w := mark (hσ := hσ) x z j g m v
    fieldNorm h κ w ≤ ENNReal.ofReal (growth c G j.degree) * 2^X.card * j.cost v h ∧
    zeroFieldNorm t w ≤ j.cost v t * 2^X.card := by
  have hs := (H.stability _ _ hx.2 (blockRegion X) (region_meas _) (Set.Subset.refl _) _ _ hgm).1
  rw [potential_full] at hs
  exact norm_weight x hz j B H hk hg hc hl hx h8 (B.potential_regular MeasurableSet.univ _ _ _) hs _

def noiseCost (K r : ℝ) (n : ℕ) :=
  2^n * (1+|K| * r^(-(n:ℝ)/2))

lemma cost_pos (K r : ℝ) (n : ℕ) (hr : 0 < r) : 0 < noiseCost K r n := by
  unfold noiseCost; positivity

include H hk ha hl hx in
theorem noise_size (n : ℕ) (hn : n ≤ 9) (ζ : VX) :
    size (referenceRadius L e) ζ ^ n ≤ ENNReal.ofReal (noiseCost K₀ κ' n) *
      ENNReal.ofReal (fluctReg κ (fluctuationStrength L e κ') ζ) := by
  let t := referenceRadius L e
  let α := fluctuationStrength L e κ'
  let R := fluctReg κ α ζ
  let u := directionNorm σ hσ X ζ / t
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr hl
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  have hr : 0 < R := by unfold R fluctReg largeReg; positivity
  have hu : 0 ≤ u := div_nonneg (apply_nonneg _ _) ht.le
  have he : α ^ (-(n:ℝ)/2) = κ'^(-(n:ℝ)/2)*t^n := by
    unfold α fluctuationStrength t referenceRadius
    rw [Real.mul_rpow ha.le (by positivity),← Real.rpow_mul hL.le,← Real.rpow_mul_natCast hL.le]
    congr 2; ring
  have hm : u^n ≤ |K₀| * κ'^(-(n:ℝ)/2) * R := by
    unfold u
    rw [div_pow,div_le_iff₀ (pow_pos ht _)]
    have h := H.pointwiseFluctuation _ _ hx.2 ζ n hn
    refine h.trans ?_
    change K₀ * α ^ (-(n:ℝ)/2) * R ≤ _
    rw [he,← mul_assoc,mul_right_comm _ (t^n)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hr.le) (by positivity)
  rw [size,← ENNReal.ofReal_pow (add_nonneg hu zero_le_one),← ENNReal.ofReal_mul (cost_pos _ _ _ ha).le]
  apply ENNReal.ofReal_le_ofReal
  change (u+1)^n ≤ noiseCost K₀ κ' n * R
  unfold noiseCost
  rw [mul_assoc,add_mul,one_mul]
  rcases le_total u 1 with h|h
  · have hk₀ : 1 ≤ R := by
      have hk' : 0 ≤ κ := by assumption
      have hα : 0 ≤ α := by unfold α fluctuationStrength; positivity
      exact one_le_mul_of_one_le_of_one_le
        (Real.one_le_exp (mul_nonneg hk' (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          by split <;> simp)))
        (Real.one_le_exp (mul_nonneg hα (sum_nonneg fun _ _ => sq_nonneg _)))
    refine (pow_le_pow_left₀ (by positivity) (show u+1 ≤ 2 by linarith) n).trans ?_
    exact le_mul_of_one_le_right (by positivity) (hk₀.trans (le_add_of_nonneg_right (by positivity)))
  · refine (pow_le_pow_left₀ (by positivity) (show u+1 ≤ 2*u by linarith) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hm.trans (le_add_of_nonneg_left hr.le)) (by positivity)

end
end ConformalPhi4.BMS.Wick
