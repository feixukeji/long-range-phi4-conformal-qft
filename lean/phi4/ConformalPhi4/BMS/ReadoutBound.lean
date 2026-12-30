import ConformalPhi4.BMS.Readout
import ConformalPhi4.PairNew

/-! 一致的 A11 抽取系数预算。九阶为星范数留下 d^(1/4) 的余量，
用于吸收在 L 以后选定的半径比。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Readout
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    {K₁ K₀ Kᵥ Cₗ A κ κ' c cmin γK ε d p δ η : ℝ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}

lemma single (hl : 1 ≤ L) (hx : IsPoly L 0 X) (f : Finset Blk → ℝ≥0∞)
    {b : ℝ} (hf : polymerNorm L 0 0 f ≤ ENNReal.ofReal b) :
    f X ≤ ENNReal.ofReal ((L:ℝ)^(-5:ℝ) * b) := by
  have h := root_sum (y := hx.1.1.choose) f {X}
    (fun Y hy => by rw [mem_singleton.mp hy]; exact ⟨hx,hx.1.1.choose_spec⟩)
  rw [sum_singleton] at h
  have h1 : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hp := zero_lt_one.trans_le h1
  have hw : ENNReal.ofReal ((L:ℝ)^5) ≤ polymerWeight L 0 X := by
    simp only [polymerWeight,zero_mul,Real.rpow_zero,one_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ h1 (by
      have := card_pos.mpr hx.1.1
      omega))
  have hu := (mul_le_mul_of_nonneg_right hw zero_le).trans (h.trans hf)
  rw [Real.rpow_neg hp.le,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu zero_le)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one,one_mul]

lemma ratio (hn : 9 ≤ n) (hl : 1 ≤ L) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (hc : 0 < cmin) (hc' : cmin ≤ c) (hd : d ∈ Set.Ioc (0:ℝ) 1)
    (hs : ((L:ℝ)/cmin)^n * d^(1/4:ℝ) ≤ 1) :
    (referenceRadius L ε / activityRadius c d)^n ≤ d^2 := by
  have hp := hd.1
  have hc₀ := hc.trans_le hc'
  obtain ⟨hr,hr'⟩ := reference_bounds hl he
  rw [activityRadius, Real.rpow_neg hp.le, div_mul_eq_div_div, div_inv_eq_mul, mul_pow,
    ← Real.rpow_mul_natCast hp.le]
  have h9 : (9:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ ((L:ℝ)/cmin)^n * d^((1/4:ℝ)+2) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity)
        (div_le_div₀ (by positivity) hr' hc hc') _)
        (Real.rpow_le_rpow_of_exponent_ge hp hd.2 (by linarith)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Real.rpow_add hp,Real.rpow_two,← mul_assoc]
      exact mul_le_of_le_one_left (sq_nonneg _) hs

def allowance (K₁ K₀ A : ℝ) := cost K₁ * (K₀ * 2^8 * (2*A))

theorem allowance_pos (h₁ : 0 < K₁) (h₀ : 0 < K₀) (ha : 0 < A) :
    0 < allowance K₁ K₀ A := mul_pos (cost_pos h₁) (by positivity)

theorem per_polymer (hn : 9 ≤ n) (hl : 1 ≤ L) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (h₁ : 0 < K₁) (h₀ : 0 < K₀) (ha : 0 < A) (hc : 0 < c)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) (hr : d*(referenceRadius L ε)^4 ≤ 1)
    (hm : (referenceRadius L ε / activityRadius c d)^n ≤ d^2)
    (H : LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε d p D M)
    {u : StepInput σ hσ} (hu : InStepRange n L A A κ c ε d δ η u)
    (hμ : ‖u.m‖ ≤ d) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) :
    let a := stepRCoef L ε D.cov M.P u X
    let t := referenceRadius L ε
    let S := allowance K₁ K₀ A * (L:ℝ)^(-5:ℝ) * d^(11/4-η)
    t^4*‖a 0‖ ≤ S ∧ t^2*‖a 1‖ ≤ S ∧ ‖a 5‖ ≤ S ∧
    ∀ j : Fin 3, t^2*‖a (j.castAdd 3 + 2)‖ ≤ S := by
  intro a t S
  obtain ⟨K,hK⟩ := hu.regular X hx
  let h := activityRadius c d
  have hd₀ := hd.1
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have ht : 1 ≤ t := Real.one_le_rpow hL (by linarith [he.1])
  have ht₀ := zero_lt_one.trans_le ht
  have hh : 0 < h := by unfold h activityRadius; positivity
  have hg : ‖u.g‖ ≤ 3*d := by
    have hnorm := norm_sub_norm_le u.g (d:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg hd₀.le] at hnorm
    linarith [hu.couplings.1]
  let b := (L:ℝ)^(-(3-ε)/2)*(D.Cp:E3 → ℝ) 0
  have hb : |b| ≤ K₁ := (local_variances hl he D le_rfl).2.1
  let T := (L:ℝ)^(-5:ℝ)
  let R := T * (2*A) * d^(11/4-η)
  have hT : 0 < T := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hR : 0 ≤ R := by unfold R; positivity
  have f : fieldNorm n h κ K ≤ ENNReal.ofReal (T*(A*d^(3/4-η))) := by
    rw [hK]
    exact single hl hx _ hu.activity
  have z : zeroFieldNorm n t K ≤ ENNReal.ofReal (T*(A*d^(11/4-η))) := by
    rw [hK]
    exact single hl hx _ hu.zeroActivity
  have hs : zeroFieldNorm n t K + ENNReal.ofReal ((t/h)^n)*fieldNorm n h κ K ≤
      ENNReal.ofReal R := by
    refine (add_le_add z (mul_le_mul (ENNReal.ofReal_le_ofReal hm) f zero_le zero_le)).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have heq : d^(11/4-η) = d^2 * d^(3/4-η) := by
      rw [← Real.rpow_two,← Real.rpow_add hd₀]
      congr 1
      ring
    unfold R
    rw [heq]
    exact le_of_eq (by ring)
  obtain ⟨_,hf,_,hj⟩ := H.taylorFluctuation 0 X hx K
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs)
  rw [hK] at hf
  have hv : zeroFieldNorm n t (averagedR M.P (restrictSmooth σ hσ X) (u.R X)) ≤
      ENNReal.ofReal (K₀ * 2^8 * R) := by
    have hh' := hj.trans (mul_le_mul (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h8) h₀.le))
      hs zero_le zero_le)
    rw [hK,← ENNReal.ofReal_mul (by positivity)] at hh'
    exact hh'
  rw [show S = cost K₁ * (K₀ * 2^8 * R) by unfold S allowance R T; ring]
  exact bound hn hl hx h8 h₁ hb hg hμ ht hr (by positivity) hf hv

end
end ConformalPhi4.BMS.Order.Readout
