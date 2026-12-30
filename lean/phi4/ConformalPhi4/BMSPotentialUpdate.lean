import ConformalPhi4.BMSExtractionGeometry
import ConformalPhi4.BMSEstimates

/-! A11 中抽取项的分块积分与 Wick 势。 -/

open Finset MeasureTheory Set

namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling

variable {K₁ ε : ℝ} {σ L : ℕ}

private theorem covariancePower_continuous (D : CovarianceData K₁ σ L ε) (p : ℕ) :
    Continuous (covariancePower L (scalingDimension ε) D.cov p) :=
  ((continuous_const.mul ((sm_cont D.C).comp (continuous_const_smul _))).pow p).sub
    ((sm_cont D.Cp).pow p)

theorem covariancePower_zero_of_norm (D : CovarianceData K₁ σ L ε) (hL : 0 < L)
    (p : ℕ) {x : E3} (hx : 1 ≤ ‖x‖) : covariancePower L (scalingDimension ε) D.cov p x = 0 := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hx' : 1 ≤ euclideanLength x := hx.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    (fun i => PiLp.norm_apply_le (WithLp.toLp 2 x : R3) i))
  have hΓ : (D.Γ : E3 → ℝ) ((L : ℝ) • x) = 0 := by
    apply D.support
    change (L : ℝ) ≤ ‖(L : ℝ) • (WithLp.toLp 2 x : R3)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    exact le_mul_of_one_le_right hpos.le hx'
  have hC := D.covariance_split ((L : ℝ) • x)
  rw [hΓ, zero_add, inv_smul_smul₀ hpos.ne'] at hC
  have hscale : (L : ℝ) ^ (2 * scalingDimension ε) * (L : ℝ) ^ (-(3 - ε) / 2) = 1 := by
    rw [← Real.rpow_add hpos, show 2 * scalingDimension ε + (-(3 - ε) / 2) = 0 by
      unfold scalingDimension; ring, Real.rpow_zero]
  simp only [covariancePower, CovarianceData.cov, hC, ← mul_assoc, hscale, one_mul, sub_self]

theorem covariancePower_integrable (D : CovarianceData K₁ σ L ε) (hL : 0 < L) (p : ℕ) :
    Integrable (covariancePower L (scalingDimension ε) D.cov p) := by
  apply (covariancePower_continuous D p).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) 1) ?_
  intro z hz
  apply covariancePower_zero_of_norm D hL p
  exact le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)

/-- Summing local covariance sections yields the coefficients used in nextCouplings. -/
theorem sum_covarianceSection (D : CovarianceData K₁ σ L ε) (hL : 0 < L) (p : ℕ)
    {l : Blk} {x : E3} (hx : x ∈ cb l) :
    ∑ W ∈ sm L l, covarianceSection L (scalingDimension ε) D.cov p W x =
      ∫ z, covariancePower L (scalingDimension ε) D.cov p z :=
  sum_kernel_sections hL hx (covariancePower_integrable D hL p) fun _ =>
    covariancePower_zero_of_norm D hL p

theorem covarianceSection_measurable (D : CovarianceData K₁ σ L ε) (p : ℕ) (W : Finset Blk) :
    Measurable (covarianceSection L (scalingDimension ε) D.cov p W) := by
  let k := covariancePower L (scalingDimension ε) D.cov p
  let f : E3 × E3 → ℝ := (tX W).indicator (fun z => k (z.1 - z.2))
  have hf : Measurable f := ((covariancePower_continuous D p).measurable.comp
    (measurable_fst.sub measurable_snd)).indicator (tX_meas W)
  have heq : (fun x : E3 => ∫ y : E3, f (x, y)) =
      covarianceSection L (scalingDimension ε) D.cov p W := by
    funext x
    exact integral_indicator ((tX_meas W).preimage (measurable_const.prodMk measurable_id))
  rw [← heq]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem covarianceSection_bound (D : CovarianceData K₁ σ L ε) (hL : 0 < L)
    (p : ℕ) (W : Finset Blk) (x : E3) :
    ‖covarianceSection L (scalingDimension ε) D.cov p W x‖ ≤
      ∫ z, ‖covariancePower L (scalingDimension ε) D.cov p z‖ := by
  let k := covariancePower L (scalingDimension ε) D.cov p
  have hi : Integrable (fun y => k (x - y)) := (integrable_comp_sub_left k x).2
    (covariancePower_integrable D hL p)
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_le_integral hi.norm
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _))).trans_eq ?_)
  exact integral_sub_left_eq_self (fun z => ‖k z‖) volume x


/-- The sum of the Q extraction terms after the Q vacuum term is removed. -/
theorem sum_extractQ_sub_vacuum (D : CovarianceData K₁ σ L ε) (hL : 0 < L) (gL : ℂ)
    {hσ : 2 ≤ σ} {l : Blk} (φ : Field σ hσ {l}) :
    ∑ W ∈ sm L l, (extractQ L (scalingDimension ε) D.cov gL W φ -
        12 * gL ^ 2 * (∫ x in cb l, covarianceSection L (scalingDimension ε) D.cov 4 W x : ℝ)) =
      potential Set.univ
        (36 * (∫ z, covariancePower L (scalingDimension ε) D.cov 2 z : ℝ) * gL ^ 2)
        (48 * (∫ z, covariancePower L (scalingDimension ε) D.cov 3 z : ℝ) * gL ^ 2)
        ((D.Cp : E3 → ℝ) 0) φ := by
  classical
  let s (p : ℕ) (W : Finset Blk) (x : E3) : ℂ :=
    covarianceSection L (scalingDimension ε) D.cov p W x
  let W₄ (x : E3) : ℂ := wick4 ((D.Cp : E3 → ℝ) 0) (blockValue φ x)
  let W₂ (x : E3) : ℂ := wick2 ((D.Cp : E3 → ℝ) 0) (blockValue φ x)
  let f (W : Finset Blk) (x : E3) : ℂ := 36 * s 2 W x * W₄ x + 48 * s 3 W x * W₂ x
  let G (W : Finset Blk) (x : E3) : ℂ := 12 * s 4 W x
  have ht : ContinuousOn (blockValue φ) (cube l.pos) :=
    ((fieldHasTraces φ).1 ⟨l, mem_singleton_self l⟩ (zeroIndex 2)).1
  have hiW4 : IntegrableOn W₄ (cb l) := by
    apply IntegrableOn.mono_set _ cb_sub_cube
    apply ContinuousOn.integrableOn_compact (cube_compact l.pos)
    unfold W₄ wick4
    fun_prop
  have hiW2 : IntegrableOn W₂ (cb l) := by
    apply IntegrableOn.mono_set _ cb_sub_cube
    apply ContinuousOn.integrableOn_compact (cube_compact l.pos)
    unfold W₂ wick2
    fun_prop
  have hmul (p : ℕ) (W : Finset Blk) {u : E3 → ℂ} (hu : IntegrableOn u (cb l)) :
      IntegrableOn (fun x => s p W x * u x) (cb l) := by
    refine hu.bdd_mul (c := ∫ z, ‖covariancePower L (scalingDimension ε) D.cov p z‖)
      (Complex.continuous_ofReal.measurable.comp
      (covarianceSection_measurable D p W)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    exact (Complex.norm_real _).trans_le (covarianceSection_bound D hL p W x)
  have hif (W : Finset Blk) : IntegrableOn (f W) (cb l) := by
    change Integrable (f W) (volume.restrict (cb l))
    refine (((hmul 2 W hiW4).const_mul 36).add ((hmul 3 W hiW2).const_mul 48)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp [f, mul_assoc]
  have hiG (W : Finset Blk) : IntegrableOn (G W) (cb l) := by
    have hu : IntegrableOn (fun _ : E3 => (1 : ℂ)) (cb l) := integrableOn_const (by simp [cb_vol])
    change Integrable (G W) (volume.restrict (cb l))
    simpa only [G, mul_one] using (hmul 4 W hu).const_mul 12
  have hterm (W : Finset Blk) :
      extractQ L (scalingDimension ε) D.cov gL W φ -
        12 * gL ^ 2 * (∫ x in cb l, covarianceSection L (scalingDimension ε) D.cov 4 W x : ℝ) =
      gL ^ 2 * ∫ x in cb l, f W x := by
    have hq : extractQ L (scalingDimension ε) D.cov gL W φ =
        gL ^ 2 * ∫ x in cb l, (f W x + G W x) := by
      unfold extractQ
      congr 1
      apply setIntegral_congr_fun (cb_meas l)
      intro x hx
      simp only [f, G, s, W₄, W₂, wick4, wick2, CovarianceData.cov]
      push_cast
      ring
    have h0 : 12 * gL ^ 2 * (∫ x in cb l, covarianceSection L (scalingDimension ε) D.cov 4 W x : ℝ) =
        gL ^ 2 * ∫ x in cb l, G W x := by
      rw [← integral_complex_ofReal]
      simp only [G, s, integral_const_mul]
      ring
    rw [hq, h0, integral_add (hif W) (hiG W)]
    ring
  simp_rw [hterm]
  rw [← mul_sum, ← integral_finsetSum _ (fun W _ => hif W), ← integral_const_mul]
  have hsingle : (univ : Finset (↥({l} : Finset Blk))) = {⟨l, mem_singleton_self l⟩} := by
    ext x
    simp [Subtype.ext_iff, mem_singleton.1 x.property]
  simp only [potential, hsingle, sum_singleton, Set.univ_inter]
  apply setIntegral_congr_fun (cb_meas l)
  intro x hx
  have hsec (p : ℕ) : (∑ W ∈ sm L l, s p W x) =
      (∫ z, covariancePower L (scalingDimension ε) D.cov p z : ℝ) := by
    simpa only [Complex.ofReal_sum, s] using congrArg Complex.ofReal (sum_covarianceSection D hL p hx)
  change gL ^ 2 * (∑ W ∈ sm L l, f W x) = _
  simp only [f, sum_add_distrib, ← sum_mul, ← mul_sum, hsec, W₄, W₂, blockValue]
  ring

private theorem integral_shrink_kids (hL : Odd L) {l : Blk} (hl : l.lev = 1)
    (f : E3 → ℂ) (hf : ContinuousOn f (cube l.pos)) :
    (∑ x ∈ kids L {l}, ∫ y in cb x, f ((L : ℝ)⁻¹ • y)) =
      ((L : ℝ) ^ 3 : ℝ) • ∫ y in cb l, f y := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hlev (x : Blk) (hx : x ∈ kids L {l}) : x.lev = 0 := by
    have hh := congrArg Blk.lev ((Bulk.kids_one hL hl).1 hx)
    simp only [up, hl] at hh
    omega
  have hfi (x : Blk) (hx : x ∈ kids L {l}) :
      IntegrableOn (fun y => f ((L : ℝ)⁻¹ • y)) (cb x) := by
    apply IntegrableOn.mono_set _ cb_sub_cube
    apply ContinuousOn.integrableOn_compact (cube_compact x.pos)
    refine hf.comp (continuous_const_smul _).continuousOn (fun y hy => ?_)
    rw [← (Bulk.kids_one hL hl).1 hx]
    exact shrink_cube hL x ⟨y, hy, rfl⟩
  have heq := Measure.setIntegral_comp_smul_of_pos (volume : Measure E3)
    (fun y => f ((L : ℝ)⁻¹ • y)) (cb l) hp
  rw [FSp.smul_cb hL (j := 0) hl,
    integral_biUnion_finset _ (fun x _ => cb_meas x) (FSp.cb_disj hlev) hfi] at heq
  simp only [smul_smul, inv_mul_cancel₀ hp.ne', one_smul,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at heq
  rw [heq, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), one_smul]


open Classical in
/-- After reblocking, an R extraction with constant scalar sums and vanishing mixed sums
changes only the two Wick couplings. -/
theorem sum_localExtractR_sub_vacuum (hL : Odd L) (d c : ℝ) {hσ : 2 ≤ σ}
    {l : Blk} (hl : l.lev = 1) (φ : Field σ hσ {l})
    (a : Finset Blk → Fin 6 → ℂ) (a₄ a₂ : ℂ)
    (h₄ : ∀ x ∈ kids L {l}, ∑ X ∈ sm L x, a X 0 = a₄)
    (h₂ : ∀ x ∈ kids L {l}, ∑ X ∈ sm L x, a X 1 = a₂)
    (h₁ : ∀ x ∈ kids L {l}, ∀ ν : Fin 3, ∑ X ∈ sm L x, a X (ν.castAdd 3 + 2) = 0) :
    let ct := (L : ℝ) ^ (-(2 * d)) * c
    let α₄ := ((L : ℝ) ^ (3 - 4 * d) : ℝ) * a₄
    let α₂ := ((L : ℝ) ^ (3 - 2 * d) : ℝ) * a₂
    (∑ W ∈ sm L l, (localExtractR L d W a φ -
        ∑ X ∈ FSp.clos L W, ∑ _x ∈ X.filter (fun x => up (L := L) x = l), wickConstant ct (a X))) =
      potential Set.univ α₄ (α₂ + 6 * (c : ℂ) * α₄) c φ := by
  classical
  dsimp only
  let s := (L : ℝ) ^ (-d)
  let ct := (L : ℝ) ^ (-(2 * d)) * c
  let t (z : E3) := s * blockValue φ z
  let dt (ν : Fin 3) (z : E3) := (L : ℝ) ^ (-d - 1) * blockPartial φ ν z
  let pol (X : Finset Blk) (z : E3) := extractionPolynomial (a X) (t z) (fun ν => dt ν z)
  let f (z : E3) : ℂ := a₄ * (wick4 ct (t z) : ℂ) + (a₂ + 6 * (ct : ℂ) * a₄) * (wick2 ct (t z) : ℂ)
  have ht : ContinuousOn t (cube l.pos) := by
    exact continuousOn_const.mul ((fieldHasTraces φ).1 ⟨l, mem_singleton_self l⟩ (zeroIndex 2)).1
  have hdt (ν : Fin 3) : ContinuousOn (dt ν) (cube l.pos) := by
    apply continuousOn_const.mul
    exact ((fieldHasTraces φ).1 ⟨l, mem_singleton_self l⟩ _).1
  have hf : ContinuousOn f (cube l.pos) := by
    unfold f wick4 wick2
    fun_prop
  have hpol (X : Finset Blk) : ContinuousOn (pol X) (cube l.pos) := by
    unfold pol extractionPolynomial
    have hmix : ContinuousOn (fun z => ∑ ν : Fin 3, a X (ν.castAdd 3 + 2) * (t z : ℂ) * (dt ν z : ℂ))
        (cube l.pos) := by
      apply continuousOn_finsetSum
      intro ν _
      have hν := hdt ν
      fun_prop
    fun_prop
  have hsum (x : Blk) (hx : x ∈ kids L {l}) (z : E3) :
      (∑ X ∈ sm L x, pol X z) - (∑ X ∈ sm L x, wickConstant ct (a X)) = f z := by
    have hmix : ∑ X ∈ sm L x, ∑ ν : Fin 3, a X (ν.castAdd 3 + 2) * (t z : ℂ) * (dt ν z : ℂ) = 0 := by
      rw [Finset.sum_comm]
      exact sum_eq_zero fun ν _ => by rw [← sum_mul, ← sum_mul, h₁ x hx ν, zero_mul, zero_mul]
    simp only [pol, extractionPolynomial, wickConstant, sum_add_distrib, ← sum_mul, ← mul_sum,
      h₄ x hx, h₂ x hx, hmix, f, wick4, wick2]
    push_cast
    ring
  have hI (x : Blk) (hx : x ∈ kids L {l}) (X : Finset Blk) :
      IntegrableOn (fun y => pol X ((L : ℝ)⁻¹ • y)) (cb x) := by
    apply IntegrableOn.mono_set _ cb_sub_cube
    apply ContinuousOn.integrableOn_compact (cube_compact x.pos)
    refine (hpol X).comp (continuous_const_smul _).continuousOn (fun y hy => ?_)
    rw [← (Bulk.kids_one hL hl).1 hx]
    exact shrink_cube hL x ⟨y, hy, rfl⟩
  have hblock (x : Blk) (hx : x ∈ kids L {l}) :
      (∑ X ∈ sm L x, ∫ y in cb x, pol X ((L : ℝ)⁻¹ • y)) -
        (∑ X ∈ sm L x, wickConstant ct (a X)) = ∫ y in cb x, f ((L : ℝ)⁻¹ • y) := by
    have hc (v : ℂ) : (∫ _ in cb x, v) = v := by
      simp [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, cb_vol]
    rw [← integral_finsetSum _ (fun X _ => hI x hx X)]
    have hu : IntegrableOn (fun _ : E3 => ∑ X ∈ sm L x, wickConstant ct (a X)) (cb x) :=
      integrableOn_const (by simp [cb_vol])
    have hconst := hc (∑ X ∈ sm L x, wickConstant ct (a X))
    rw [← hconst, ← integral_sub (integrable_finsetSum _ (fun X _ => hI x hx X)) hu]
    apply setIntegral_congr_fun (cb_meas x)
    intro y hy
    exact hsum x hx _
  have hp : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hpow (n : ℕ) : (L : ℝ) ^ 3 * s ^ n = (L : ℝ) ^ (3 - (n : ℝ) * d) := by
    rw [show (L : ℝ) ^ (3 : ℕ) = (L : ℝ) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm,
      show s ^ n = (L : ℝ) ^ (-d * n) from (Real.rpow_mul_natCast hp.le (-d) n).symm,
      ← Real.rpow_add hp]
    congr 1
    ring
  have hct : ct = s ^ 2 * c := by
    rw [show s ^ 2 = (L : ℝ) ^ (-d * (2 : ℕ)) from (Real.rpow_mul_natCast hp.le (-d) 2).symm]
    dsimp [ct]
    congr 2
    ring
  change (∑ W ∈ sm L l, ((∑ X ∈ FSp.clos L W, ∑ x ∈ X.filter (fun x => up (L := L) x = l),
    ∫ y in cb x, pol X ((L : ℝ)⁻¹ • y)) - ∑ X ∈ FSp.clos L W,
        ∑ _x ∈ X.filter (fun x => up (L := L) x = l), wickConstant ct (a X))) = _
  rw [sum_sub_distrib, sum_closed_extraction hL hl, sum_closed_extraction hL hl, ← sum_sub_distrib,
    sum_congr rfl hblock, integral_shrink_kids hL hl f hf, ← integral_smul]
  have hsingle : (univ : Finset (↥({l} : Finset Blk))) = {⟨l, mem_singleton_self l⟩} := by
    ext x
    simp [Subtype.ext_iff, mem_singleton.1 x.property]
  simp only [potential, hsingle, sum_singleton, Set.univ_inter]
  apply setIntegral_congr_fun (cb_meas l)
  intro z hz
  have hp₂ := congrArg Complex.ofReal (hpow 2)
  have hp₄ := congrArg Complex.ofReal (hpow 4)
  push_cast at hp₂ hp₄
  simp only [f, hct, t, wick4, wick2, Complex.real_smul]
  rw [← hp₂, ← hp₄]
  change _ = _
  simp only [blockValue]
  push_cast
  ring


private theorem potential_add {hσ : 2 ≤ σ} {X : Finset Blk} (φ : Field σ hσ X)
    (g m g' m' : ℂ) (c : ℝ) :
    potential Set.univ g m c φ + potential Set.univ g' m' c φ =
      potential Set.univ (g + g') (m + m') c φ := by
  simp only [potential, Set.univ_inter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have ht := ((fieldHasTraces φ).1 x (zeroIndex 2)).1
  have hint (a b : ℂ) : IntegrableOn (fun y => a * (wick4 c (fieldTrace φ x (zeroIndex 2) y) : ℂ) +
      b * (wick2 c (fieldTrace φ x (zeroIndex 2) y) : ℂ)) (cb x.val) := by
    apply IntegrableOn.mono_set _ cb_sub_cube
    apply ContinuousOn.integrableOn_compact (cube_compact x.val.pos)
    unfold wick4 wick2
    fun_prop
  rw [← integral_add (hint g m) (hint g' m')]
  apply setIntegral_congr_fun (cb_meas x.val)
  intro y hy
  dsimp only
  ring

/-- Algebraic potential update after the scalar extraction sums have been identified. -/
theorem potential_nextCouplings_of_sums (D : CovarianceData K₁ σ L ε) (hL : Odd L)
    {hσ : 2 ≤ σ} {l : Blk} (hl : l.lev = 1) (φ : Field σ hσ {l}) (g m : ℂ)
    (a : Finset Blk → Fin 6 → ℂ)
    (h₄ : ∀ x ∈ kids L {l}, ∑ X ∈ sm L x, a X 0 = ∑ X ∈ sm L FSp.Δ₀, a X 0)
    (h₂ : ∀ x ∈ kids L {l}, ∑ X ∈ sm L x, a X 1 = ∑ X ∈ sm L FSp.Δ₀, a X 1)
    (h₁ : ∀ x ∈ kids L {l}, ∀ ν : Fin 3, ∑ X ∈ sm L x, a X (ν.castAdd 3 + 2) = 0) :
    let d := scalingDimension ε
    let gL := ((L : ℝ) ^ (3 - 4 * d) : ℝ) * g
    let mL := ((L : ℝ) ^ (3 - 2 * d) : ℝ) * m
    let gm := nextCouplings L d D.cov g m a
    potential Set.univ gm.1 gm.2 ((D.Cp : E3 → ℝ) 0) φ =
      potential Set.univ gL mL ((D.Cp : E3 → ℝ) 0) φ -
        ∑ W ∈ sm L l, extractF₁ L d D.cov gL W a φ := by
  classical
  let d := scalingDimension ε
  let c := (D.Cp : E3 → ℝ) 0
  let gL := ((L : ℝ) ^ (3 - 4 * d) : ℝ) * g
  let mL := ((L : ℝ) ^ (3 - 2 * d) : ℝ) * m
  let gm := nextCouplings L d D.cov g m a
  let q₄ : ℂ := 36 * (∫ z, covariancePower L d D.cov 2 z : ℝ) * gL ^ 2
  let q₂ : ℂ := 48 * (∫ z, covariancePower L d D.cov 3 z : ℝ) * gL ^ 2
  let α₄ : ℂ := ((L : ℝ) ^ (3 - 4 * d) : ℝ) * ∑ X ∈ sm L FSp.Δ₀, a X 0
  let α₂ : ℂ := ((L : ℝ) ^ (3 - 2 * d) : ℝ) * ∑ X ∈ sm L FSp.Δ₀, a X 1
  have hF : (∑ W ∈ sm L l, extractF₁ L d D.cov gL W a φ) =
      potential Set.univ q₄ q₂ c φ + potential Set.univ α₄ (α₂ + 6 * (c : ℂ) * α₄) c φ := by
    rw [← sum_extractQ_sub_vacuum D hL.pos gL φ,
      ← sum_localExtractR_sub_vacuum hL d c hl φ a _ _ h₄ h₂ h₁, ← sum_add_distrib]
    apply sum_congr rfl
    intro W hW
    simp only [extractF₁, extractF₀, CovarianceData.cov]
    ring
  change potential Set.univ gm.1 gm.2 c φ =
    potential Set.univ gL mL c φ - ∑ W ∈ sm L l, extractF₁ L d D.cov gL W a φ
  apply eq_sub_iff_add_eq.mpr
  rw [hF, ← add_assoc, potential_add, potential_add]
  have hg : gm.1 + q₄ + α₄ = gL := by
    simp only [gm, nextCouplings, q₄, gL, α₄]
    ring
  have hm : gm.2 + q₂ + (α₂ + 6 * (c : ℂ) * α₄) = mL := by
    simp only [gm, nextCouplings, q₂, α₂, α₄, gL, mL, c, CovarianceData.cov]
    ring
  rw [hg, hm]

end ConformalPhi4.BMS
