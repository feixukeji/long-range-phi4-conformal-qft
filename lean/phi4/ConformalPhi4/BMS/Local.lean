import ConformalPhi4.BMS.LocalParameters
import ConformalPhi4.BMS.PBound
import ConformalPhi4.BMS.QBound
import ConformalPhi4.BMS.CovarianceBounds

/-! 附录 A，局部估计的共同参数。保留增大常数及缩小阈值的余量，
使树求和、抽取和余项估计可以使用同一组参数。 -/

open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling GaussianSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem coupling_widen {A d δ : ℝ} (ha : 0 < A) (hd : d ∈ Set.Ioc (0:ℝ) 1)
    (hδ : δ ≤ 1/6) {g m : ℂ} (h : InCouplingRange A d δ g m) :
    InCouplingRange A d (1/6) g m :=
  ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (by linarith)) ha.le)⟩

/-- The local estimates use the upper bound on ε only through the two
scaling inequalities. In particular d need not be comparable to ε. -/
theorem local_explicit (n : ℕ) (K₁ : ℝ) (h₁ : 0 < K₁) :
    ∃ Kᵥ > 0, ∀ (σ : ℕ) (hs : 4 ≤ σ) (A : ℝ), 0 < A →
    ∀ (κ κ' : ℝ), 0 < κ → 2*κ ≤ budget K₁ σ → κ' ∈ Set.Ioc 0 κ →
    ∃ cmax > 0, ∀ cmin > 0,
    ∃ K > 0, ∃ Kγ : ℝ → ℝ, (∀ γ > 0, 0 < Kγ γ) ∧
    ∀ (p : ℝ) (L : ℕ), 1 ≤ L → ∃ C > 0, ∃ d₀ > 0,
    ∀ ε ∈ Set.Ioo (0:ℝ) 1, (L:ℝ)^ε ≤ 2 →
    ∀ d ∈ Set.Ioc (0:ℝ) 1, d ≤ d₀ → (L:ℝ)^2 * (A * d^(2-1/6:ℝ)) ≤ d →
    ∀ c ∈ Set.Icc cmin cmax,
    ∀ (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D), ∀ γ > 0,
    ∀ K₀ ≥ K, ∀ Cₗ ≥ C,
      LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c γ (Kγ γ) σ L
        ((by decide : 2 ≤ 4).trans hs) ε d p D M := by
  obtain ⟨V,hV,hv⟩ := covariance_v_bound K₁ h₁
  refine ⟨V,hV,?_⟩
  intro σ hs A hA κ κ' hk hkb hk'
  let hσ := (by decide : 2 ≤ 4).trans hs
  let B := max 1 (max K₁ A)
  have hB : 1 ≤ B := le_max_left _ _
  have hBK : K₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBA : A ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨cs,hcs,ds,hds,st⟩ := stable_potential_uniform n B hB
  obtain ⟨cp,hcp,pp⟩ := localP_uniform n σ hs B hB
  obtain ⟨cq,hcq,qq⟩ := localQ_uniform n σ hs B κ hB hk
  refine ⟨min cs (min cp cq),by positivity,?_⟩
  intro cmin hmin
  obtain ⟨Kf,hKf,hf⟩ := pointwise_fluctuation_bound n σ hs
  obtain ⟨Kt,hKt,ht⟩ := taylor_fluctuation_uniform n σ hs h₁ hk hkb hk'
  choose! G hG hfield using fun γ (h : 0 < γ) => pointwise_field_bound n σ hs κ γ hk h
  choose! T hT htay using fun γ (h : 0 < γ) => taylor_field_uniform n σ hs κ γ cmin hk h hmin
  refine ⟨max Kf Kt,hKf.trans_le (le_max_left _ _),fun γ => max (G γ) (T γ),
    fun γ h => (hG γ h).trans_le (le_max_left _ _),?_⟩
  intro p L hL
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hl' := zero_lt_one.trans_le hl
  have hL' : 0 < L := hL
  have hk'p := hk'.1
  obtain ⟨P,hP,dp,hdp,hp⟩ := pp κ (κ'*(L:ℝ)^(-2:ℝ)) L hk (by positivity) hl
  obtain ⟨Q,hQ,dq,hdq,hq⟩ := qq L hL L p hl
  let δ := min (min ds (cs^4/(L:ℝ)^4)) (min dp dq)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨max P Q,hP.trans_le (le_max_left _ _),δ,hδ,?_⟩
  intro ε hε hlε d hd' hδ' hm c hc D M γ hg K₀ hK Cₗ hC
  obtain ⟨hd₀,hdr⟩ := le_min_iff.mp hδ'
  have hdp := hd'.1
  have hd₁ := hd'.2
  have hε' : ε ∈ Set.Ioc (0:ℝ) 1 := ⟨hε.1,hε.2.le⟩
  obtain ⟨hra,hrb⟩ := reference_bounds hL hε'
  obtain ⟨hα,hα'⟩ := fluctuation_strength_bounds hL hε' hk'
  have hα₀ : 0 < fluctuationStrength L ε κ' :=
    lt_of_lt_of_le (by positivity) hα
  obtain ⟨hbc,hbt,hbp⟩ := local_variances hL hε' D hBK
  have hcp' := hmin.trans_le hc.1
  have hh : 0 < activityRadius c d := by unfold activityRadius; positivity
  have hr : d * referenceRadius L ε ^ 4 ≤ cs^4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hra.le hrb 4) hdp.le).trans
      ((le_div_iff₀ (by positivity)).mp (le_min_iff.mp hd₀).2)
  have rh {s : ℝ} (hh' : c ≤ s) : d * activityRadius c d ^ 4 ≤ s ^ 4 := by
    rw [radius_fourth hdp]
    exact pow_le_pow_left₀ hcp'.le hh' 4
  obtain ⟨hcs',hcpq⟩ := le_min_iff.mp hc.2
  obtain ⟨hp',hq'⟩ := le_min_iff.mp hcpq
  obtain ⟨hKf',hKt'⟩ := max_le_iff.mp hK
  obtain ⟨hpC,hqC⟩ := max_le_iff.mp hC
  refine ⟨fun _ _ hX => regulator_bound h₁ hk (by linarith) hk' hL hε.1 M hX,
    ?_,?_,?_,?_,?_,hv hL' hε.1 hε.2 D,?_,?_⟩
  · intro X i _ ζ j hj
    refine (hf hα₀ hα' ζ j hj).trans ?_
    unfold fluctReg largeReg
    gcongr
  · intro Z i hz h8 Y hY hY' hy φ j hj
    refine (hfield γ hg hL' hz h8 Y hY hY' hy d hdp hd₁ φ j hj).trans ?_
    unfold largeReg
    gcongr
    exact le_max_left _ _
  · intro X i _ Y hY hY' g m hu
    obtain ⟨hr₁,hg₁,hm₁,hr₂,hg₂,hm₂⟩ := local_couplings hL hε' hlε hdp hm hu
    have s := st (hσ := hσ) (trace_bound_uniform hs) Y hY hY'
    have sd := (le_min_iff.mp hd₀).1
    exact ⟨s g m _ d _ _ hdp sd hr₁ hg₁ hm₁ hbc hh hra (rh hcs') hr,
      s g m _ d _ _ hdp sd hr₁ hg₁ hm₁ hbt hh hra (rh hcs') hr,
      s _ _ _ d _ _ hdp sd hr₂ hg₂ hm₂ hbp hh hra (rh hcs') hr⟩
  · intro l g m δ _ hδ hu
    obtain ⟨hr₁,hg₁,hm₁,_⟩ := local_couplings hL hε' hlε hdp hm
      (coupling_widen hA ⟨hdp,hd₁⟩ hδ hu)
    obtain ⟨h₁',h₂'⟩ := hp l g m _ _ d _ _ _ hdp (le_min_iff.mp hdr).1 hr₁ hg₁ hm₁
      hbc hbt hh (rh hp') hra hrb hα
    exact ⟨h₁'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpC (by positivity))),
      h₂'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpC hdp.le))⟩
  · intro i g m w hu hw
    obtain ⟨hr₁,hg₁,hm₁,_⟩ := local_couplings hL hε' hlε hdp hm hu
    obtain ⟨h₁',h₂'⟩ := hq i g m w D.C d _ _ hdp (le_min_iff.mp hdr).2 hr₁ hg₁ hm₁
      (hw.trans hBA) (fun u hu x hx => (D.shortDistance u hu x hx).1.trans hBK)
      D.reflection_C hh (rh hq') hra hrb
    exact ⟨h₁'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hqC (by positivity))),
      h₂'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hqC (sq_nonneg _)))⟩
  · intro i X hx K h r S hs'
    obtain ⟨hi,hd'',hjet,hz⟩ := ht hL hε.1 M hx K hh hs'
    refine ⟨hi,hd'',fun ζ => (hjet ζ).trans ?_,hz.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hKt' (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)) zero_le
    · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hKt' (by positivity))) zero_le
  · intro Z i hz h8 Y hY hY' hy K H hH φ h S hs'
    refine (htay γ hg hL' hz h8 Y hY hY' hy hdp hd₁ hc.1 K H hH φ hs').trans ?_
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply ENNReal.ofReal_le_ofReal
    unfold largeReg
    gcongr
    exact le_max_right _ _

theorem local_uniform (n : ℕ) (K₁ : ℝ) (h₁ : 0 < K₁) :
    ∃ Kᵥ > 0, ∀ (σ : ℕ) (hs : 4 ≤ σ) (A : ℝ), 0 < A →
    ∀ (κ κ' : ℝ), 0 < κ → 2*κ ≤ budget K₁ σ → κ' ∈ Set.Ioc 0 κ →
    ∃ cmax > 0, ∀ cmin > 0,
    ∃ K > 0, ∃ Kγ : ℝ → ℝ, (∀ γ > 0, 0 < Kγ γ) ∧
    ∀ (p : ℝ) (L : ℕ), 1 ≤ L → ∃ C > 0, ∃ e > 0, e < 1 ∧ A*e ≤ 1 ∧ (L:ℝ)^e ≤ 2 ∧
    ∀ ε ∈ Set.Ioc (0:ℝ) e, ∀ d ∈ Set.Ioc (0:ℝ) (A*ε), ∀ c ∈ Set.Icc cmin cmax,
    ∀ (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D), ∀ γ > 0,
    ∀ K₀ ≥ K, ∀ Cₗ ≥ C,
      LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c γ (Kγ γ) σ L
        ((by decide : 2 ≤ 4).trans hs) ε d p D M := by
  obtain ⟨V,hV,h⟩ := local_explicit n K₁ h₁
  refine ⟨V,hV,fun σ hs A hA κ κ' hk hb hk' => ?_⟩
  obtain ⟨cmax,hc,hc'⟩ := h σ hs A hA κ κ' hk hb hk'
  refine ⟨cmax,hc,fun cmin hmin => ?_⟩
  obtain ⟨K,hK,G,hG,hu⟩ := hc' cmin hmin
  refine ⟨K,hK,G,hG,fun p L hl => ?_⟩
  obtain ⟨C,hC,d₀,hd₀,H⟩ := hu p L hl
  obtain ⟨e,he,he',ha,hLε,hd⟩ := local_threshold hA hl hd₀
  refine ⟨C,hC,e,he,he',ha,hLε,fun ε hε d hd' => ?_⟩
  obtain ⟨hδ,hd₁,hm⟩ := hd ε hε d hd'
  exact H ε ⟨hε.1,hε.2.trans_lt he'⟩
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hl) hε.2).trans hLε)
    d ⟨hd'.1,hd₁⟩ hδ hm

end
end ConformalPhi4.BMS.Order
