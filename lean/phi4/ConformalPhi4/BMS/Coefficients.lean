import ConformalPhi4.BMS.Vacuum

/-! 附录 A，步系数估计。先于 L 选取 K₀；固定 L 后缩小 d 的阈值。
真空项的常数无需对 L 一致。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical Readout
noncomputable section
set_option maxHeartbeats 1400000
attribute [local irreducible] Readout.count

variable {σ n L : ℕ} {K₁ K A cmin : ℝ}

theorem readout_threshold (n L : ℕ) (cmin A : ℝ) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ∈ Set.Ioc (0:ℝ) d₀, d ≤ 1 ∧
      d*(L:ℝ)^4 ≤ 1 ∧ ((L:ℝ)/cmin)^n * d^(1/4:ℝ) ≤ 1 ∧
      (L:ℝ)^2*(A*d^(2-1/6:ℝ)) ≤ d := by
  have h : ∀ᶠ d in 𝓝[>] (0:ℝ), d ≤ 1 ∧ d*(L:ℝ)^4 ≤ 1 ∧
      ((L:ℝ)/cmin)^n * d^(1/4:ℝ) ≤ 1 ∧ (L:ℝ)^2*(A*d^(2-1/6:ℝ)) ≤ d := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds one_pos),
      eventually_power_le ((L:ℝ)^4) one_pos (by norm_num : (0:ℝ)<1),
      eventually_power_le (((L:ℝ)/cmin)^n) one_pos (by norm_num : (0:ℝ)<1/4),
      eventually_power_le ((L:ℝ)^2*A) one_pos (by norm_num : (1:ℝ)<2-1/6)]
      with d hd h1 h2 h3
    refine ⟨hd,?_,?_,?_⟩
    · simpa only [Real.rpow_one,Real.rpow_zero,mul_one,mul_comm] using h1
    · simpa only [Real.rpow_zero,mul_one] using h2
    · simpa only [Real.rpow_one,one_mul,mul_assoc] using h3
  obtain ⟨d₀,hp,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  exact ⟨d₀,hp,fun _ hd => hu hd⟩

private lemma alpha_le {t r S : ℝ} {a : Finset Blk → ℂ} (hL : 1 ≤ L)
    (ht : 0 ≤ t) (hr : t ≤ r) (hs : 0 ≤ S)
    (h : ∀ X, IsPoly L 0 X → X.card ≤ 8 → r * ‖a X‖ ≤ S) :
    ‖(t:ℂ) * ∑ X ∈ sm L FSp.Δ₀, a X‖ ≤ Readout.count*S := by
  rw [mul_sum]
  refine sm_sum hL _ hs fun X hx => ?_
  obtain ⟨hp,h8,_⟩ := (mem_sm_iff hL).mp hx
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans (h X hp h8)

/-- Keep the additional three powers of the scale in the quartic readout.
The combined bound in `StepEstimates` uses the weaker mass exponent. -/
lemma quartic_readout {ε d η R : ℝ} {a : Finset Blk → ℂ} (hL : 1 ≤ L)
    (hR : 0 ≤ R) (hd : 0 < d)
    (h : ∀ X, IsPoly L 0 X → X.card ≤ 8 →
      (referenceRadius L ε)^4 * ‖a X‖ ≤ R * (L:ℝ)^(-5:ℝ) * d^(11/4-η)) :
    ‖((L:ℝ)^ε:ℝ) * ∑ X ∈ sm L FSp.Δ₀, a X‖ ≤
      Readout.count * (R * (L:ℝ)^(-8:ℝ) * d^(11/4-η)) := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  refine alpha_le hL (by positivity) le_rfl (by positivity) fun X hx h8 => ?_
  have eq : (L:ℝ)^ε = (L:ℝ)^(-3:ℝ) * (referenceRadius L ε)^4 := by
    rw [referenceRadius, ← Real.rpow_mul_natCast hl.le, ← Real.rpow_add hl]
    congr 1
    ring
  rw [eq, mul_assoc]
  apply (mul_le_mul_of_nonneg_left (h X hx h8) (Real.rpow_pos_of_pos hl (-3)).le).trans_eq
  rw [show (-8:ℝ) = -3 + -5 by norm_num, Real.rpow_add hl]
  ring

theorem coefficients_uniform (hn : 9 ≤ n) (h₁ : 0 < K₁) (hK : 0 < K) (ha : 0 < A)
    (hc : 0 < cmin) :
    ∃ B > 0, ∀ L : ℕ, Odd L → 3 ≤ L →
    ∃ C > 0, ∃ d₀ > 0, ∀ {K₀ Kᵥ Cₗ κ κ' c γK ε gbar p η : ℝ} {σ : ℕ} {hσ : 2 ≤ σ},
    B ≤ K₀ → C ≤ Cₗ → cmin ≤ c → ε ∈ Set.Ioo (0:ℝ) 1 → (L:ℝ)^ε ≤ 2 →
    gbar ∈ Set.Ioc (0:ℝ) d₀ → η ∈ Set.Icc (0:ℝ) (3/16) →
    ∀ {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D},
    LocalEstimates n K₁ K Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε gbar p D M →
    ∀ (δ : ℝ) (u : StepInput σ hσ), 0 ≤ δ → δ ≤ 1/6 →
    InStepRange n L A A κ c ε gbar δ η u →
    let aR := stepRCoef L ε D.cov M.P u
    let α₄ : ℂ := ((L : ℝ)^ε : ℝ) * ∑ X ∈ sm L FSp.Δ₀, aR X 0
    let α₂ : ℂ := ((L : ℝ)^((3+ε)/2) : ℝ) * ∑ X ∈ sm L FSp.Δ₀, aR X 1
    let av := 36 * ∫ y, covariancePower L (scalingDimension ε) D.cov 2 y
    let bv := 48 * ∫ y, covariancePower L (scalingDimension ε) D.cov 3 y
    ‖α₄‖ + ‖α₂‖ ≤ K₀ * (L : ℝ)^(-5 : ℝ) * gbar^(11/4-η) ∧
      |av| ≤ K₀ * Real.log L ∧ |bv| ≤ K₀ * (L : ℝ)^(3/2 : ℝ) ∧
      ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm L l, stepF₀ L ε D.cov M.P u W l‖ ≤ Cₗ * gbar^2 := by
  obtain ⟨B,hB,hb⟩ := covariance_ab_bound K₁ h₁
  let R := allowance K₁ K A
  have hR : 0 < R := allowance_pos h₁ hK ha
  refine ⟨max B (2*Readout.count*R),hB.trans_le (le_max_left _ _),?_⟩
  intro L ho hl
  obtain ⟨d₀,hd₀,h⟩ := readout_threshold n L cmin A
  refine ⟨max 1 (vacuumPrice L K₁ R),one_pos.trans_le (le_max_left _ _),d₀,hd₀,?_⟩
  intro K₀ Kᵥ Cₗ κ κ' c γK ε d p η σ hσ hK₀ hC hc' he hLe hd hη D M H δ u _ hδ hu a α₄ α₂ av bv
  obtain ⟨hd',hr,hq,hm⟩ := h d hd
  have hdp := hd.1
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have he' : ε ∈ Set.Ioc (0:ℝ) 1 := ⟨he.1,he.2.le⟩
  have hcouple : InCouplingRange A d (1/6) u.g u.m :=
    ⟨hu.couplings.1,hu.couplings.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hdp hd' (by linarith)) ha.le)⟩
  obtain ⟨_,_,hμ,_,hg,_⟩ := local_couplings ho.pos he' hLe hdp hm hcouple
  obtain ⟨ht,ht'⟩ := reference_bounds ho.pos he'
  have h4 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 4) hdp.le).trans hr
  have hratio := ratio hn ho.pos he' hc hc' ⟨hdp,hd'⟩ hq
  let t := referenceRadius L ε
  have ht₁ : 1 ≤ t := Real.one_le_rpow hL (by linarith [he.1])
  let S := R * (L:ℝ)^(-5:ℝ)*d^(11/4-η)
  have hS : 0 ≤ S := by unfold S; positivity
  have hp (X) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) :=
    per_polymer hn ho.pos he' h₁ hK ha (hc.trans_le hc') ⟨hdp,hd'⟩ h4 hratio H hu hμ hx h8
  have h₂ : (L:ℝ)^((3+ε)/2) = t^2 := by
    unfold t referenceRadius
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  have ha₄ : ‖α₄‖ ≤ Readout.count*S := by
    refine (quartic_readout (a := fun X => a X 0) (ε := ε) (η := η) ho.pos hR.le hdp
      fun X hx h8 => (hp X hx h8).1).trans ?_
    unfold S
    have := count_nonneg
    gcongr
    norm_num
  have ha₂ : ‖α₂‖ ≤ Readout.count*S :=
    alpha_le ho.pos (by positivity) h₂.le hS fun X hx h8 => (hp X hx h8).2.1
  obtain ⟨hbase,hprice⟩ := max_le_iff.mp hK₀
  obtain ⟨hav,hbv⟩ := hb hl he.1 he.2 D
  refine ⟨(add_le_add ha₄ ha₂).trans ?_,
    hav.trans (mul_le_mul_of_nonneg_right hbase (Real.log_nonneg hL)),
    hbv.trans (mul_le_mul_of_nonneg_right hbase (by positivity)),?_⟩
  · refine le_trans (b := 2*Readout.count*R*(L:ℝ)^(-5:ℝ)*d^(11/4-η)) ?_ (by gcongr)
    unfold S
    exact le_of_eq (by ring)
  · have hs : S ≤ R*d^2 := by
      have hi : (L:ℝ)^(-5:ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
      exact mul_le_mul (mul_le_of_le_one_right hR.le hi)
        ((Real.rpow_le_rpow_of_exponent_ge hdp hd' (by linarith [hη.2] : (2:ℝ) ≤ 11/4-η)).trans_eq
          (Real.rpow_two _)) (by positivity) hR.le
    have hw (X) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) :
        ‖a X 0‖ ≤ R*d^2 ∧ ‖a X 1‖ ≤ R*d^2 ∧ ‖a X 5‖ ≤ R*d^2 := by
      obtain ⟨h₀,h₁',h₅,_⟩ := hp X hx h8
      exact ⟨(le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht₁)).trans (h₀.trans hs),
        (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht₁)).trans (h₁'.trans hs),h₅.trans hs⟩
    intro l hlev
    exact (vacuum ho he' h₁ M hdp u hg hR hw l hlev).trans
      (mul_le_mul_of_nonneg_right (max_le_iff.mp hC).2 (sq_nonneg _))

end
end ConformalPhi4.BMS.Order
