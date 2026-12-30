import ConformalPhi4.BMS.NormAlgebra
import ConformalPhi4.BMS.Interpolation
import ConformalPhi4.BMSBudget

/-! 把一次三阶和一次四阶 Schwarz 估计合并成两种余项界。
圆盘指数分别取允许范围内的端点，因而常数不依赖 η、δ。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {m n σ L : ℕ} {hσ : 2 ≤ σ} {h t κ d r B C : ℝ}
  {F : ℂ → RemainderData σ hσ} {Q : RemainderData σ hσ}

def radius (r d a : ℝ) := r*d^(-a)

lemma radius_mono (hr : 0 < r) (hd : d ∈ Set.Ioc (0:ℝ) 1)
    {a b : ℝ} (hab : a ≤ b) : radius r d a ≤ radius r d b :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (neg_le_neg hab)) hr.le

lemma radius_threshold (hr : 0 < r) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ∈ Set.Ioc (0:ℝ) d₀, 1 < radius r d (3/16) := by
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (eventually_power_le 1 (half_pos hr) (by norm_num : (0:ℝ) < 3/16))
  refine ⟨δ,hδ,fun d hd => ?_⟩
  have hu : 1 * d^(3/16:ℝ) ≤ r/2*d^(0:ℝ) := h hd
  rw [Real.rpow_zero,mul_one,one_mul] at hu
  rw [radius,Real.rpow_neg hd.1.le,← div_eq_mul_inv,one_lt_div (Real.rpow_pos_of_pos hd.1 _)]
  linarith

lemma radius_power (hr : 0 < r) (hd : 0 < d) (a : ℝ) (m : ℕ) (W : ℝ) :
    W / (radius r d a)^m = W / r^m * d^(a*m) := by
  rw [radius,Real.rpow_neg hd.le,mul_pow,inv_pow,Real.rpow_mul_natCast hd.le]
  field_simp

lemma scaled_bound (star : Bool) (hh : 0 < h) (hr : 0 < r)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) (hC : 0 ≤ C)
    (hf : Smooth n L Q) {a b : ℝ} (hab : a*m ≤ b)
    (hq : normAt star n L h κ Q ≤ ENNReal.ofReal (C*d^b))
    {z : ℂ} (hz : ‖z‖ ≤ radius r d a) :
    normAt star n L h κ (z^m • Q) ≤ ENNReal.ofReal (r^m*C) := by
  have hp := hd.1
  refine (normAt_mul star hh hf _).trans ((mul_le_mul_of_nonneg_left hq zero_le).trans ?_)
  rw [← ENNReal.ofReal_mul (norm_nonneg _), norm_pow]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz m)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hd.2 hab) hC)
    (by positivity) (by unfold radius; positivity)) ?_
  rw [radius,Real.rpow_neg hp.le,Real.rpow_mul_natCast hp.le,mul_pow,inv_pow]
  exact le_of_eq (by field_simp)

def defect (F : ℂ → RemainderData σ hσ) (Q : RemainderData σ hσ) (m : ℕ) (z : ℂ) :=
  F z - z^m • Q

def errorPrice (m : ℕ) (r B C : ℝ) := (B + r^m*C) / r^(m+1)

lemma errorPrice_nn (m : ℕ) (hr : 0 < r) (hb : 0 ≤ B) (hc : 0 ≤ C) :
    0 ≤ errorPrice m r B C := by unfold errorPrice; positivity

theorem truncate (hs : 4 ≤ σ) (hl : 1 ≤ L) (hh : 0 < h) (ht : 0 < t)
    (hr : 0 < r) (hd : d ∈ Set.Ioc (0:ℝ) 1) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hf : ∀ X, IsPoly L 1 X → EntireJet n (fun z => F z X))
    (hq : Smooth n L Q) (hv : ∀ X, IsPoly L 1 X → ∀ φ, Vanish m (fun z => defect F Q m z X φ))
    {a b x y : ℝ} (ha : 1 < radius r d a) (hb' : 1 < radius r d b)
    (hx : a*m ≤ x) (hy : b*m ≤ y)
    (h₀ : globalFieldNorm n L 1 0 h κ Q ≤ ENNReal.ofReal (C*d^x))
    (h₁ : globalZeroNorm n L 1 0 t Q ≤ ENNReal.ofReal (C*d^y))
    (h₂ : ∀ z : ℂ, ‖z‖ ≤ radius r d a → globalFieldNorm n L 1 0 h κ (F z) ≤ ENNReal.ofReal B)
    (h₃ : ∀ z : ℂ, ‖z‖ ≤ radius r d b → globalZeroNorm n L 1 0 t (F z) ≤ ENNReal.ofReal B) :
    globalFieldNorm n L 1 0 h κ (F 1 - Q) ≤
        ENNReal.ofReal (errorPrice m r B C * d^(a*((m+1:ℕ):ℝ))) ∧
    globalZeroNorm n L 1 0 t (F 1 - Q) ≤
        ENNReal.ofReal (errorPrice m r B C * d^(b*((m+1:ℕ):ℝ))) := by
  have H (X) (hX : IsPoly L 1 X) : EntireJet n (fun z => defect F Q m z X) :=
    (hf X hX).sub ((EntireJet.scalar (a := fun z => z^m) (by fun_prop)).mul
      (EntireJet.fixed (hq X hX)))
  have hF (z) : Smooth n L (F z) := fun X hx => (hf X hx).smooth z
  have hD (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (radius r d a)) :
      globalFieldNorm n L 1 0 h κ (defect F Q m z) ≤ ENNReal.ofReal (B+r^m*C) := by
    have hz' : ‖z‖ ≤ radius r d a := (mem_ball_zero_iff.mp hz).le
    rw [ENNReal.ofReal_add hb (by positivity)]
    exact (normAt_sub false (h := h) (κ := κ) (hF z) (hq.mul _)).trans (add_le_add
      (h₂ z hz') (scaled_bound false hh hr hd hc hq hx (κ := κ) h₀ hz'))
  have hD' (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (radius r d b)) :
      globalZeroNorm n L 1 0 t (defect F Q m z) ≤ ENNReal.ofReal (B+r^m*C) := by
    have hz' : ‖z‖ ≤ radius r d b := (mem_ball_zero_iff.mp hz).le
    rw [ENNReal.ofReal_add hb (by positivity)]
    exact (normAt_sub true (h := t) (κ := κ) (hF z) (hq.mul _)).trans (add_le_add
      (h₃ z hz') (scaled_bound true ht hr hd hc hq hy (κ := κ) h₁ hz'))
  have hres := Vanish.global_schwarz hs hl hh ha hb' (by positivity) H hv hD hD'
  rw [radius_power hr hd.1,radius_power hr hd.1,
    show defect F Q m 1 = F 1 - Q by simp [defect]] at hres
  exact hres

theorem path_one (L : ℕ) (ho : Odd L) (ε : ℝ) (D : Cov) (P : Measure Sm)
    (u : StepInput σ hσ) :
    path L ho ε D P u 1 = concreteK L ho (scalingDimension ε) D P id u := by
  funext X φ
  have hct : -(2*scalingDimension ε) = -(3-ε)/2 := by unfold scalingDimension; ring
  have hg : 3 - 4 * scalingDimension ε = ε := by unfold scalingDimension; ring
  have e₁ (a b : ℂ) : a + (b-a) = b := by ring
  have e₂ (a b c : ℂ) : a + b + (c-a-b) = c := by ring
  simp only [path,concreteK,counter,single,activity,vacuum,ctAt,extractF₁,hg,hct,
    stepF₀,id_eq,one_pow,one_mul,e₂,e₁]
  rfl

end
end ConformalPhi4.BMS.Order.Interpolation
