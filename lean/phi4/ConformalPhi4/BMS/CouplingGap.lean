import ConformalPhi4.BMS.Change
import ConformalPhi4.BMSConcreteCritical

/-! 在改变二阶项所用的复圆盘上，保留正的四次部分和质量余量。 -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {K₁ K Kᵥ C A κ κ' c G ε d δ η : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}

def gapCost (K₁ K : ℝ) (L : ℕ) := (4*(Real.log L + (L:ℝ)^(3/2:ℝ)) + 2 + 6*K₁)*K

lemma gapCost_pos (h₁ : 0 < K₁) (hK : 0 < K) (hl : 1 ≤ L) : 0 < gapCost K₁ K L := by
  have := Real.log_nonneg (by exact_mod_cast hl : 1 ≤ (L:ℝ))
  unfold gapCost
  positivity

def scaledG (L : ℕ) (ε : ℝ) (u : StepInput σ hσ) : ℂ := ((L:ℝ)^ε:ℝ)*u.g
def scaledM (L : ℕ) (ε : ℝ) (u : StepInput σ hσ) : ℂ := ((L:ℝ)^((3+ε)/2):ℝ)*u.m

lemma scaled_box (hl : 1 ≤ L) (he : ε ∈ Set.Ioc (0:ℝ) 1) (hlε : (L:ℝ)^ε ≤ 4/3)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) (hA : 0 < A) (hδ : δ ≤ 1/6)
    (hm : (L:ℝ)^2*(4*A*d^(2-1/6:ℝ)) ≤ d)
    {u : StepInput σ hσ} (hu : InStepRange n L A A κ c ε d δ η u) :
    d/2 ≤ (scaledG L ε u).re ∧ ‖scaledG L ε u‖ ≤ 2*d ∧ ‖scaledM L ε u‖ ≤ d/4 := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hp := hd.1
  have hg := coupling_widen hA hd hδ hu.couplings
  have hq := local_couplings hl he (by linarith) hp
    (show (L:ℝ)^2*(A*d^(2-1/6:ℝ)) ≤ d by linarith) hg
  refine ⟨hq.2.2.2.1,?_,?_⟩
  · have hs := norm_sub_norm_le u.g (d:ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hp.le] at hs
    rw [scaledG,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith [hg.1,mul_le_mul_of_nonneg_right hlε (norm_nonneg u.g)]
  · rw [scaledM,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    refine le_trans (mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hL
      (by linarith [he.2] : (3+ε)/2 ≤ 2)).trans_eq (Real.rpow_two _))
      hg.2 (norm_nonneg _) (sq_nonneg _)) ?_
    linarith

theorem gap (ho : Odd L) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (h₁ : 0 < K₁) (hK : 0 < K) (hd : d ∈ Set.Ioc (0:ℝ) 1)
    (hη : η ≤ 3/16) (u : StepInput σ hσ) (v : WeightedKernels)
    (hg : ‖scaledG L ε u‖ ≤ 2*d) :
    let aR := stepRCoef L ε D.cov M.P u
    let α₄ : ℂ := ((L : ℝ)^ε : ℝ) * ∑ X ∈ sm L FSp.Δ₀, aR X 0
    let α₂ : ℂ := ((L : ℝ)^((3+ε)/2) : ℝ) * ∑ X ∈ sm L FSp.Δ₀, aR X 1
    let av := 36 * ∫ y, covariancePower L (scalingDimension ε) D.cov 2 y
    let bv := 48 * ∫ y, covariancePower L (scalingDimension ε) D.cov 3 y
    let out := concreteStep L ho (scalingDimension ε) D.cov M.P id v u
    ‖α₄‖ + ‖α₂‖ ≤ K * (L : ℝ)^(-5 : ℝ) * d^(11/4-η) →
    |av| ≤ K * Real.log L → |bv| ≤ K * (L : ℝ)^(3/2 : ℝ) →
    ‖out.g - scaledG L ε u‖ ≤ gapCost K₁ K L * d^2 ∧
      ‖out.m - scaledM L ε u‖ ≤ gapCost K₁ K L * d^2 := by
  intro aR α₄ α₂ av bv out hα ha hb
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hp := zero_lt_one.trans_le hl
  have hlog := Real.log_nonneg hl
  have hd' := hd.1
  have hc := (local_variances ho.pos he D le_rfl).2.2
  have hsum : ‖α₄‖ + ‖α₂‖ ≤ K*d^2 :=
    hα.trans (mul_le_mul (mul_le_of_le_one_right hK.le
      (Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)))
      ((Real.rpow_le_rpow_of_exponent_ge hd' hd.2 (by linarith : (2:ℝ) ≤ 11/4-η)).trans_eq
        (Real.rpow_two _)) (by positivity) hK.le)
  have h₄ := (le_add_of_nonneg_right (norm_nonneg α₂)).trans hsum
  have h₂ := (le_add_of_nonneg_left (norm_nonneg α₄)).trans hsum
  have hgp := pow_le_pow_left₀ (norm_nonneg _) hg 2
  have ha' := mul_le_mul ha hgp (sq_nonneg _) (mul_nonneg hK.le hlog)
  have hb' := mul_le_mul hb hgp (sq_nonneg _) (by positivity)
  have hc' := mul_le_mul hc h₄ (norm_nonneg _) h₁.le
  have hl₁ : 0 ≤ K*Real.log L*d^2 := by positivity
  have hl₂ : 0 ≤ K*(L:ℝ)^(3/2:ℝ)*d^2 := by positivity
  have hl₃ : 0 ≤ K₁*K*d^2 := by positivity
  have hl₄ : 0 ≤ K*d^2 := by positivity
  have hg' : out.g - scaledG L ε u = -(av:ℂ)*(scaledG L ε u)^2 - α₄ := by
    simp only [out,concreteStep,nextCouplings,scaledG,α₄,aR,stepRCoef,id_eq,av,
      show 3 - 4*scalingDimension ε = ε by unfold scalingDimension; ring,
      show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring]
    push_cast
    ring
  have hm' : out.m - scaledM L ε u =
      -(bv:ℂ)*(scaledG L ε u)^2 - α₂ - 6*(D.cov.Cp 0:ℂ)*α₄ := by
    rw [show out.m - scaledM L ε u = _ from concreteStep_mass_correction (D := D) (M := M)
      (hL := ho) u v]
    unfold scaledG
    ring
  rw [hg',hm']
  unfold gapCost
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    linarith only [ha',h₄,hl₂,hl₃,hl₄]
  · refine ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)).trans ?_
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_pow,
      norm_mul (6*(D.cov.Cp 0:ℂ)) α₄,norm_mul (6:ℂ) _,Complex.norm_ofNat,
      Complex.norm_real (D.cov.Cp 0), Real.norm_eq_abs (D.cov.Cp 0)]
    change |(D.cov.Cp 0)| * ‖α₄‖ ≤ K₁*(K*d^2) at hc'
    linarith only [hb',h₂,hc',hl₁,hl₄]

def finalQ (L : ℕ) (ho : Odd L) (ε : ℝ) (D : Cov) (P : Measure Sm)
    (v : WeightedKernels) (u : StepInput σ hσ) : RemainderData σ hσ :=
  let out := concreteStep L ho (scalingDimension ε) D P id v u
  fun X φ => localQ L 1 out.g D.Cp out.w (X := X) φ *
    Complex.exp (-potential Set.univ out.g out.m (D.Cp 0) φ)

theorem actual_change_uniform (hn : 9 ≤ n) (hs : 4 ≤ σ) (h₁ : 0 < K₁) (ha : 0 < A)
    (hk : 0 < κ) (Kᵥ : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ cmin K : ℝ, 0 < cmin → 0 < K →
    ∀ (L : ℕ) (ho : Odd L), 3 ≤ L →
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ {Cₗ κ' G c ε d δ η : ℝ} {hσ : 2 ≤ σ}, C ≤ Cₗ → c ∈ Set.Icc cmin c₀ →
    ε ∈ Set.Ioc (0:ℝ) (1/5) → (L:ℝ)^ε ≤ 4/3 → d ∈ Set.Ioc (0:ℝ) d₀ →
    δ ∈ Set.Icc (0:ℝ) (1/6) → η ∈ Set.Icc (0:ℝ) (3/16) →
    ∀ {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D},
    LocalEstimates n K₁ K Kᵥ Cₗ A κ κ' c (1/8) G σ L hσ ε d 0 D M →
    ∀ (u : StepInput σ hσ) (v : WeightedKernels),
    InStepRange n L A A κ c ε d δ η u → CovarianceKernels L ε D.cov v →
    changes n L (activityRadius c d) (referenceRadius L ε) κ d C
      (second L ho ε D.cov v u) (finalQ L ho ε D.cov M.P v u) := by
  let B := max 1 (max K₁ (Kᵥ+A))
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨c₀,hc₀,hc⟩ := change_uniform n σ hs hB hk
  refine ⟨c₀,hc₀,?_⟩
  intro cmin K hmin hK L ho hl
  obtain ⟨K',hK',hcoef⟩ := coefficients_uniform hn h₁ hK ha hmin
  obtain ⟨C₁,hC₁,d₁,hd₁,h₀⟩ := hcoef L ho hl
  obtain ⟨C₂,hC₂,d₂,hd₂,h₂⟩ := hc L ho.pos (gapCost K₁ K' L) (gapCost_pos h₁ hK' ho.pos)
  obtain ⟨d₃,hd₃,h₃⟩ := readout_threshold n L cmin (4*A)
  refine ⟨max C₁ C₂,hC₁.trans_le (le_max_left _ _),min d₁ (min d₂ d₃),by positivity,?_⟩
  intro Cₗ κ' G c ε d δ η hσ hC hcc he hlε hd hδ hη D M H u v hu hv
  have he' : ε ∈ Set.Ioc (0:ℝ) 1 := ⟨he.1,by linarith [he.2]⟩
  obtain ⟨hd₀,hd'⟩ := hd
  obtain ⟨hda,hdb⟩ := le_min_iff.mp hd'
  obtain ⟨hdb,hdc⟩ := le_min_iff.mp hdb
  obtain ⟨hdd,_,_,hm⟩ := h₃ d ⟨hd₀,hdc⟩
  obtain ⟨hr,hg,hμ⟩ := scaled_box ho.pos he' hlε ⟨hd₀,hdd⟩ ha hδ.2 hm hu
  obtain ⟨hα,hav,hbv,_⟩ := h₀ (le_refl K') ((max_le_iff.mp hC).1) hcc.1
    ⟨he.1,by linarith [he.2]⟩ (by linarith) ⟨hd₀,hda⟩ hη H δ u hδ.1 hδ.2 hu
  obtain ⟨h₄,h₅⟩ := gap (M := M) ho he' h₁ hK' ⟨hd₀,hdd⟩ hη.2 u v hg hα hav hbv
  have hcp := hmin.trans_le hcc.1
  have hw := (kernel_size ho he.1 hu.kernels hv H.vBound).trans
    (show Kᵥ+A ≤ B from (le_max_right _ _).trans (le_max_right _ _))
  have hcov : QEstimate.CovBound B D.Cp := fun a h x hx => (D.shortDistance a h x hx).2.trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hz := reference_bounds ho.pos he'
  have H' := h₂ ⟨hd₀,hdb⟩ (show 0 < activityRadius c d by unfold activityRadius; positivity)
    (by rw [radius_fourth hd₀]; exact pow_le_pow_left₀ hcp.le hcc.2 4) hz.1 hz.2
    D.Cp hcov D.reflection_Cp _ hw _ _ _ _ hr hg hμ h₄ h₅
  obtain ⟨hQ,hT,hf,hs',hc₁,hc₂⟩ := H'
  have m (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal (C₂*x) ≤ ENNReal.ofReal (max C₁ C₂*x) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hx)
  exact ⟨hQ,hT,hf.trans (m _ (by positivity)),hs'.trans (m _ (by positivity)),
    hc₁.trans (m _ (by positivity)),hc₂.trans (m _ (by positivity))⟩

end
end ConformalPhi4.BMS.Order.Interpolation
