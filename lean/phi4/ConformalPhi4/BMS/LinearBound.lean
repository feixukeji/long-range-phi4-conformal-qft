import ConformalPhi4.BMS.LinearGlobal

/-! 附录 A，线性收缩。`B` 在 `L` 以前选定，半径比的 `L` 依赖只出现在
零场估计中带 `gbar^(9/4)` 的项。 -/
open MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

private lemma ratio_nine {n L : ℕ} {ε d c cmin : ℝ} (hn : 9 ≤ n) (hl : 1 ≤ L)
    (he : ε ∈ Set.Ioc (0:ℝ) 1) (hd : d ∈ Set.Ioc (0:ℝ) 1)
    (hc : 0 < cmin) (hc' : cmin ≤ c) :
    (referenceRadius L ε / activityRadius c d)^n ≤ ((L:ℝ)/cmin)^n * d^(9/4:ℝ) := by
  obtain ⟨hr,hr'⟩ := reference_bounds hl he
  have hp := hd.1
  have hcp := hc.trans_le hc'
  have h9 : (9:ℝ) ≤ n := by exact_mod_cast hn
  rw [activityRadius,Real.rpow_neg hp.le,div_mul_eq_div_div,div_inv_eq_mul,mul_pow,
    ← Real.rpow_mul_natCast hp.le]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div₀ (by positivity) hr' hc hc') _)
    (Real.rpow_le_rpow_of_exponent_ge hp hd.2 (by linarith)) (by positivity) (by positivity)

private lemma global_star {σ n L : ℕ} {hσ : 2 ≤ σ} {h t κ c : ℝ}
    (u : StepInput σ hσ) (hr : (t/h)^n ≤ c) :
    polymerNorm L 0 0 (fun X => Linear.star n h t κ (u.R X)) ≤
      globalZeroNorm n L 0 0 t u.R + ENNReal.ofReal c * globalFieldNorm n L 0 0 h κ u.R := by
  let z := fun X => zeroFieldNorm n t (u.R X)
  let f := fun X => fieldNorm n h κ (u.R X)
  refine (polymerNorm_add_le L 0 0 z (fun X => ENNReal.ofReal ((t/h)^n) * f X)).trans ?_
  rw [polymerNorm_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hr) zero_le)

/-- 一般 `n ≥ 9` 的单插入平均减普通幂局部抽取。 -/
theorem linear_uniform {n σ : ℕ} {K₁ K A κ κ' cmin G : ℝ}
    (hn : 9 ≤ n) (hs : 4 ≤ σ) (h₁ : 0 < K₁) (hK : 0 < K) (ha : 0 < A)
    (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ)
    (hb : 10*κ ≤ GaussianSquare.budget K₁ σ) (hc : 0 < cmin) (hG : 0 < G) :
    ∃ B : ℝ, 0 < B ∧ ∃ L₀ : ℕ, 180 ≤ L₀ ∧ ∀ (L : ℕ) (hL : Odd L), L₀ ≤ L →
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ {Kᵥ Cₗ c ε gbar p η : ℝ} {hσ : 2 ≤ σ},
    c ∈ Set.Icc cmin 1 → ε ∈ Set.Ioc (0:ℝ) (1/5) → (L:ℝ)^ε ≤ 2 →
    gbar ∈ Set.Ioc (0:ℝ) d₀ → η ∈ Set.Icc (0:ℝ) (3/16) →
    ∀ {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D},
    LocalEstimates n K₁ K Kᵥ Cₗ A κ κ' c (1/8) G σ L hσ ε gbar p D M →
    ∀ (δ : ℝ) (u : StepInput σ hσ), 0 ≤ δ → δ ≤ 1/6 →
    InStepRange n L A A κ c ε gbar δ η u →
    let h := activityRadius c gbar
    let t := referenceRadius L ε
    let R := linearPart L hL ε D.cov M.P u
    let b := ENNReal.ofReal (B * (L:ℝ)^(-(1-ε)/2))
    let s := globalFieldNorm n L 0 0 h κ u.R
    let s₀ := globalZeroNorm n L 0 0 t u.R
    (∀ X, IsPoly L 1 X → ContDiff ℝ n (R X)) ∧
    globalFieldNorm n L 1 0 h κ R ≤ b * s ∧
    globalZeroNorm n L 1 0 t R ≤ b * (s₀ + ENNReal.ofReal (C * gbar^(9/4:ℝ)) * s) := by
  refine ⟨_,Linear.constant_pos n K₁ K cmin G,4096^9,by norm_num,?_⟩
  intro L hL hlarge
  have hl : 180 ≤ L := le_trans (by norm_num) hlarge
  have hl' : (4096:ℝ)^9 ≤ L := by exact_mod_cast hlarge
  have hℓ : 1 ≤ (L:ℝ) := by exact_mod_cast hL.pos
  have hp := zero_lt_one.trans_le hℓ
  obtain ⟨d₀,hd₀,hth⟩ := readout_threshold n L cmin A
  refine ⟨((L:ℝ)/cmin)^n,by positivity,min d₀ (cmin^4),by positivity,?_⟩
  intro Kᵥ Cₗ c ε gbar p η hσ hcc he hε hd _ D M H δ u _ hδ hu h t R b s s₀
  have he' : ε ∈ Set.Ioc (0:ℝ) 1 := ⟨he.1,by linarith [he.2]⟩
  have hg := hd.1
  obtain ⟨hd₁,hdL,_,hm⟩ := hth gbar ⟨hg,hd.2.trans (min_le_left ..)⟩
  have hd' : gbar ∈ Set.Ioc (0:ℝ) 1 := ⟨hg,hd₁⟩
  have hcoup := coupling_widen ha hd' hδ hu.couplings
  obtain ⟨_,hgu,hmu,_⟩ := local_couplings hL.pos he' hε hg hm hcoup
  have hcp := hc.trans_le hcc.1
  have hh : 1 ≤ h := by
    have hh₀ : 0 < h := by unfold h activityRadius; positivity
    apply (pow_le_pow_iff_left₀ zero_le_one hh₀.le (by decide : 4 ≠ 0)).mp
    apply (mul_le_mul_iff_right₀ hg).mp
    rw [one_pow,mul_one,radius_fourth hg]
    exact (hd.2.trans (min_le_right ..)).trans (pow_le_pow_left₀ hc.le hcc.1 _)
  have ht : 1 ≤ t := Real.one_le_rpow hℓ (by linarith [he.1])
  have hh₄ : gbar*h^4 ≤ 1 := (radius_fourth hg c).trans_le (pow_le_one₀ hcp.le hcc.2)
  have ht₄ : gbar*t^4 ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans ht) (reference_bounds hL.pos he').2 4) hg.le).trans hdL
  have B : Linear.Setup n K₁ K Kᵥ Cₗ A κ κ' c cmin G σ L hσ ε gbar p η δ D M u :=
    ⟨hn,hs,hl,he,hd',hc,hcc.1,hk,hk',hb,hK,hG,h₁,hgu,hmu,hcoup,hh,ht,hh₄,ht₄,H,hu⟩
  obtain ⟨hsmooth,hfield,hzero⟩ := B.sum_bound hL hl'
  exact ⟨hsmooth,hfield,hzero.trans (mul_le_mul_of_nonneg_left
    (global_star u (ratio_nine hn hL.pos he' hd' hc hcc.1)) zero_le)⟩

end
end ConformalPhi4.BMS.Order
