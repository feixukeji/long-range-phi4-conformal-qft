import ConformalQFT.WightmanCutTail

/-! A summable majorant for the differences of the clipped words. Its
dependence on the inverse distance to the boundary is polynomial. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1600000

def back (z : TubePoint) : R3 := WithLp.toLp 2 ![(z 0).im,(z 1).re,(z 2).re]

lemma wick_back {z : TubePoint} (hz : WickGap z) : wick (back z) = z := by
  funext i
  fin_cases i
  · change ((z 0).im:ℂ)*Complex.I = z 0
    exact Complex.ext (by simp [hz.2.1]) (by simp)
  · change ((z 1).re:ℂ) = z 1
    exact Complex.ext rfl hz.2.2.1.symm
  · change ((z 2).re:ℂ) = z 2
    exact Complex.ext rfl hz.2.2.2.symm

def loss (n : ℕ) := 4*(n+2)
def price (n : ℕ) (J : ℝ) :=
  2 * (1+n*J) * Real.exp 1 * (n+2).factorial * 32^(n+2)
def series (k : ℕ) := 1/((k:ℝ)+2)^2
def major (n : ℕ) (J L R : ℝ) := price n J * L^n * R^loss n
def growthConst (n : ℕ) (J : ℝ) := 1 + price n J * ∑' k, series k

lemma series_sum : Summable series := by
  have h := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa only [Nat.cast_add,Nat.cast_ofNat] using! h

lemma price_pos {J : ℝ} (h : 0 < J) (n : ℕ) : 0 < price n J := by
  unfold price
  positivity

lemma growth_pos {J : ℝ} (h : 0 < J) (n : ℕ) : 0 < growthConst n J :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (price_pos h n).le
    (tsum_nonneg fun k => by unfold series; positivity))

variable {R L J : ℝ}

private lemma pay (n k : ℕ) (hr : 1 ≤ R) :
    ((k:ℝ)+2)^n * Real.exp (-((k:ℝ)/2 * (1-fraction R)^2)) ≤
      (Real.exp 1 * (n+2).factorial * (32*R^4)^(n+2)) * series k := by
  have hR : 0 < R := by linarith
  let D := 32*R^4
  have hD : 0 < D := by unfold D; positivity
  have hd : 2 ≤ D := by
    have h := one_le_pow₀ hr (n := 4)
    unfold D
    linarith
  have he : -((k:ℝ)/2 * (1-fraction R)^2) = -((k:ℝ)/D) := by
    unfold D fraction
    field_simp
    ring
  let x := (k:ℝ)+2
  have hx : 0 < x := by unfold x; positivity
  have h₁ := Real.pow_div_factorial_le_exp (x/D) (by positivity) (n+2)
  have hn : 0 < ((n+2).factorial : ℝ) := by positivity
  rw [div_pow,div_le_iff₀ hn,div_le_iff₀ (by positivity)] at h₁
  have h₂ : Real.exp (x/D) ≤ Real.exp 1 * Real.exp (k/D) := by
    rw [← Real.exp_add,Real.exp_le_exp,div_le_iff₀ hD,add_mul,div_mul_cancel₀ _ hD.ne']
    unfold x
    linarith
  rw [he,Real.exp_neg,series]
  change x^n * (Real.exp (k/D))⁻¹ ≤ (Real.exp 1 * (n+2).factorial * D^(n+2)) * (1/x^2)
  rw [pow_add] at h₁
  field_simp
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ ((n+2).factorial:ℝ) * D^(n+2) by positivity)]

lemma price_bound (n k : ℕ) (hr : 1 ≤ R) (hl : 0 < L) (hj : 0 < J) :
    size n L J k * Real.exp (-((k:ℝ)/2 * (1-fraction R)^2)) ≤ major n J L R * series k := by
  have h := mul_le_mul_of_nonneg_left (pay n k hr)
    (show 0 ≤ 2 * (1+n*J) * L^n by positivity)
  unfold size capSize level major price loss
  rw [Nat.cast_add,Nat.cast_one,add_assoc (k:ℝ),one_add_one_eq_two,mul_pow]
  rw [mul_pow 32,← pow_mul] at h
  linarith only [h]

variable {ν : Law} [IsProbabilityMeasure ν] {Δ : ℝ} {S : Moments}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n : ℕ} {r : ℝ} {f : Tests n}

lemma cut_control (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hv : RealizesWords ν V)
    (hl : 0 < L) (hj : 0 < J) (hf : Exponential ν L J f)
    (hr : 0 < r) (hs : Localized r f) (k : ℕ) {z : Points n}
    (hR : 1 ≤ R) (hz : ∀ i, inside R (z i)) :
    dist (truncated V r (level L k) f z) (truncated V r (level L (k+1)) f z) ≤
      major n J L R * series k := by
  let F := truncated V r (level L k) f
  let G := truncated V r (level L (k+1)) f
  have hd : AnalyticOnNhd ℂ (F-G) (gaps n) :=
    fun y hy => (truncated_analytic hi hc hv r _ f y hy).sub (truncated_analytic hi hc hv r _ f y hy)
  rw [dist_eq_norm]
  refine le_trans (interpolate hd (size_pos hl hj n k) ?_ ?_ (fraction_mem hR) z
    (fun i => inside_reach hR (hz i))) (price_bound n k hR hl hj)
  · intro y _
    have h : capSize n L k ≤ size n L J k :=
      le_mul_of_one_le_right (by unfold capSize level; positivity)
        (le_add_of_nonneg_right (by positivity))
    refine (norm_sub_le (F y) (G y)).trans (le_trans ?_ h)
    rw [capSize,two_mul]
    exact add_le_add ((truncated_norm hv _ (level_pos hl k).le ..).trans
      (pow_le_pow_left₀ (level_pos hl k).le (level_le hl k) n)) (truncated_norm hv _ (level_pos hl _).le ..)
  intro y hy
  have hx : positiveTimes (back ∘ y) := fun i => (hy i).1
  have h := cut_real hi hc he hv hl hj hf hr hs k hx
  rw [show wick ∘ (back ∘ y) = y from funext fun i => wick_back (hy i)] at h
  exact h

end
end ConformalQFT.Spacetime.Wick
