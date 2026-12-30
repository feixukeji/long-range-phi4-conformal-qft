import ConformalPhi4.Point.Contrast

/-! §7 firstorder 的高斯积分、Wick 常数改变及对数误差。
各式在实际临界轨道和完整带协方差的平移上计算。 -/
open MeasureTheory ProbabilityTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC Flow.FC.DCutoff Dynamics Limit BMS
open Abstract (lap)
set_option maxHeartbeats 1500000

def wickDifference (c g μ a y : ℝ) :=
  (g * wick4 c (y+a) + μ * wick2 c (y+a)) - (g * wick4 c y + μ * wick2 c y)

lemma gaussian_difference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hy : HasGaussianLaw Y P)
    (hc : ∫ x, Y x ∂P = 0) {v : ℝ} (hv : ∫ x, Y x ^ 2 ∂P = v)
    (c g μ a : ℝ) :
    Integrable (fun x => wickDifference c g μ a (Y x)) P ∧
    (∫ x, wickDifference c g μ a (Y x) ∂P) =
      g * a ^ 4 - (6 * (c-v) * g - μ) * a ^ 2 := by
  let W (b : ℝ) (x : Ω) := g * wick4 c (Y x+b) + μ * wick2 c (Y x+b)
  have hh (b) : Integrable (W b) P ∧
      (∫ x, W b x ∂P) = g * wick4 (c-v) b + μ * wick2 (c-v) b := by
    obtain ⟨h₄,e₄⟩ := Wick.gaussian hy hc hv .fourth c b
    obtain ⟨h₂,e₂⟩ := Wick.gaussian hy hc hv .square c b
    simp only [Wick.Power.poly] at h₄ e₄ h₂ e₂
    refine ⟨(h₄.const_mul g).add (h₂.const_mul μ),?_⟩
    unfold W
    rw [integral_add (h₄.const_mul g) (h₂.const_mul μ),integral_const_mul,
      integral_const_mul,e₄,e₂]
  have he : (fun x => wickDifference c g μ a (Y x)) = W a - W 0 := by
    ext x; simp [wickDifference,W]
  rw [he,integral_sub' (hh a).1 (hh 0).1,(hh a).2,(hh 0).2]
  refine ⟨(hh a).1.sub (hh 0).1,?_⟩
  unfold wick4 wick2; ring

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {z : ℕ → ℕ → Law} {m : ℕ}

def quadraticTerm (A : D.Dynamics P ε) (g μ : ℝ) (n m : ℕ) :=
  let c := D.P (scalingDimension ε) 0 1 0
  let v := D.P (scalingDimension ε) ((P.L:ℝ)^m)⁻¹ 1 0
  (6 * (c-v) * (A.input g μ n).g.re - (A.input g μ n).m.re) *
    ∫ x, fullMean A n m x ^ 2

def correction (A : D.Dynamics P ε) (g μ : ℝ) (n m : ℕ) (t : ℝ) :=
  t^2 * quadraticTerm A g μ n m - t^4 * mainCoefficient A g μ n m

lemma first_order_integral (A : D.Dynamics P ε) (g μ : ℝ) (n m : ℕ) (t : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    (Y : R3 → Ω → ℝ) (hy : ∀ x, HasGaussianLaw (Y x) π)
    (hc : ∀ x, ∫ ω, Y x ω ∂π = 0)
    (hv : ∀ x, ∫ ω, Y x ω ^ 2 ∂π = D.P (scalingDimension ε) ((P.L:ℝ)^m)⁻¹ 1 0) :
    -(∫ x, ∫ ω, wickDifference (D.P (scalingDimension ε) 0 1 0)
      (A.input g μ n).g.re (A.input g μ n).m.re (t * fullMean A n m x) (Y x ω) ∂π) =
      correction A g μ n m t := by
  have hi (k : ℕ) (hk : k ≠ 0) : Integrable fun x => fullMean A n m x ^ k :=
    ((full_cont A n m).pow k).integrable_of_hasCompactSupport (Initial.power_cpt (full_cs A n m) hk)
  simp_rw [fun x => (gaussian_difference (hy x) (hc x) (hv x) (D.P (scalingDimension ε) 0 1 0)
    (A.input g μ n).g.re (A.input g μ n).m.re (t * fullMean A n m x)).2,mul_pow]
  rw [integral_sub (((hi 4 (by decide)).const_mul _).const_mul _)
    (((hi 2 (by decide)).const_mul _).const_mul _)]
  simp only [integral_const_mul,correction,quadraticTerm,mainCoefficient]
  ring

def freePart (D : DCutoff) (P : Plan N) (ε : ℝ) (n m : ℕ) :=
  Limit.variance D (scalingDimension ε) P.L n m (localTest D) / 2

def bracket (D : DCutoff) (P : Plan N) (ε : ℝ) (z : ℕ → ℕ → Law) (n m : ℕ) (t : ℝ) :=
  lap (z n m) (t • localTest D) / Real.exp (t^2 * freePart D P ε n m)

lemma log_bracket {n k : ℕ} {t : ℝ} (hb : 0 < bracket D P ε z n k t) :
    Real.log (lap (z n k) (t • localTest D)) =
      t^2 * freePart D P ε n k + Real.log (bracket D P ε z n k t) := by
  unfold bracket at hb ⊢
  have hp := (div_pos_iff_of_pos_right (Real.exp_pos _)).mp hb
  rw [Real.log_div hp.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

lemma log_error {x : ℝ} (hx : 1/2 ≤ x) : |Real.log x - (x-1)| ≤ 2 * (x-1)^2 := by
  have hp : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub,mul_inv_cancel₀ hp.ne'] at h'
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hp))]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h',mul_le_mul_of_nonneg_right hx (sq_nonneg (x-1))]

theorem expansion_of_bracket {K E : ℝ} (hk : K*ε ≤ 1/2)
    (h₁ : ∀ n : ℕ, ∀ t ∈ ({1,1/2} : Set ℝ), |bracket D P ε z n m t - 1| ≤ K*ε)
    (h₂ : ∀ n : ℕ, ∀ t ∈ ({1,1/2} : Set ℝ),
      |bracket D P ε z n m t - 1 - correction A g μ n m t| ≤ E*ε^2) :
    Expansion A g μ z m (2*K^2+E) := by
  refine fun n => ⟨freePart D P ε n m + quadraticTerm A g μ n m,fun t ht => ?_⟩
  let x := bracket D P ε z n m t
  have hx : 1/2 ≤ x := by unfold x; linarith [(abs_le.mp (h₁ n t ht)).1]
  have hb : 0 < x := by linarith
  rw [log_bracket hb]
  have he := (abs_sub_le (Real.log x) (x-1) (correction A g μ n m t)).trans
    (add_le_add (log_error hx) (h₂ n t ht))
  have hs : (x-1)^2 ≤ (K*ε)^2 := sq_le_sq.mpr ((h₁ n t ht).trans (le_abs_self _))
  rw [show t^2 * freePart D P ε n m + Real.log (bracket D P ε z n m t) -
    (t^2 * (freePart D P ε n m + quadraticTerm A g μ n m) - t^4 * mainCoefficient A g μ n m)
      = Real.log x - correction A g μ n m t by unfold x correction; ring]
  linarith only [he,hs]

end
end ConformalPhi4.Point
