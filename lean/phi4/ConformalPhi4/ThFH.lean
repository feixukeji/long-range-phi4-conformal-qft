/-
定理 F：[1] 的红外截断去掉时，截断测度在 `𝒮'(ℝ³)` 上弱收敛，极限与截断函数无关。
-/
import ConformalPhi4.ThFG
import ConformalPhi4.Determined
import ConformalPhi4.FracGauss2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

set_option linter.unusedSectionVars false

namespace ConformalPhi4

/-- 紧支的 Schwartz 函数在 `𝒮` 中稠密。 -/
lemma cs_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Dense {f : 𝓢(E, ℝ) | HasCompactSupport f} := fun f => by
  choose g hg hgε using fun j : ℕ => Determined.exists_cs f j (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  refine mem_closure_of_tendsto (f := g) (b := atTop) ?_ (Eventually.of_forall hg)
  rw [(schwartz_withSeminorms ℝ E ℝ).tendsto_nhds]
  intro i ε hε
  obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (max j₀ (max i.1 i.2))] with j hj
  have h1 : schwartzSeminormFamily ℝ E ℝ i ≤ SchwartzSep.P E j := by
    refine Finset.le_sup (f := schwartzSeminormFamily ℝ E ℝ) (Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩)
    · have := (le_max_left i.1 i.2).trans ((le_max_right j₀ _).trans hj); omega
    · have := (le_max_right i.1 i.2).trans ((le_max_right j₀ _).trans hj); omega
  have h2 : (j₀ : ℝ) ≤ j := by exact_mod_cast (le_max_left _ _).trans hj
  calc schwartzSeminormFamily ℝ E ℝ i (g j - f) ≤ SchwartzSep.P E j (g j - f) := h1 _
    _ = SchwartzSep.P E j (f - g j) := map_sub_rev _ _ _
    _ ≤ 1 / ((j : ℝ) + 1) := hgε j
    _ ≤ 1 / ((j₀ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    _ < ε := hj₀

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster FourCov FracGauss Smear CutMeas

variable {s : SD} {v : VB s} {ρ : Mollifier R3} {ℓ : ℝ} {a : ℝ} (ha : 0 < a) {g m : ℝ}

/-- 换元，非负函数。 -/
lemma lint_scale {t : ℝ} (ht : 0 < t) {f : R3 → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x = ENNReal.ofReal (t ^ 3) * ∫⁻ y : E3, f (t • WithLp.toLp 2 y) := by
  have h2 := lint_R3 fun y : E3 => f (t • WithLp.toLp 2 y)
  have h3 : (fun x : R3 => f (t • WithLp.toLp 2 (WithLp.ofLp x))) = fun x => f (t • x) := rfl
  have h1 := lintegral_map (μ := (volume : Measure R3)) hf (measurable_const_smul t)
  rw [Measure.map_addHaar_smul _ ht.ne', show Module.finrank ℝ R3 = 3 by simp, abs_of_pos (by positivity), lintegral_smul_measure, smul_eq_mul] at h1
  rw [← h2]
  show _ = _ * ∫⁻ x : R3, f (t • x)
  rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- 单位尺度的试验函数。 -/
noncomputable def fU (Δ t : ℝ) (f : 𝓢(R3, ℝ)) (y : E3) : ℝ := t ^ (3 - Δ) * f (t • WithLp.toLp 2 y)

lemma fU_cont (Δ t : ℝ) (f : 𝓢(R3, ℝ)) : Continuous (fU Δ t f) := by
  have h0 : Continuous fun y : E3 => (WithLp.toLp 2 y : R3) := PiLp.continuous_toLp 2 _
  exact continuous_const.mul (f.continuous.comp ((continuous_const_smul t).comp h0))

lemma fU_tst (Δ : ℝ) {t : ℝ} (ht : 0 < t) {f : 𝓢(R3, ℝ)} (hf : HasCompactSupport f) : ∃ R : ℕ, Tst (fU Δ t f) R := by
  obtain ⟨R₀, hR₀⟩ := hf.isBounded.subset_closedBall (0 : R3)
  obtain ⟨R, hR⟩ := exists_nat_ge (R₀ / t)
  have hs : ∀ y : E3, (R : ℝ) < ‖y‖ → fU Δ t f y = 0 := fun y hy => by
    have h1 : f (t • WithLp.toLp 2 y) = 0 := by
      by_contra h
      have h3 := hR₀ (subset_tsupport _ h)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h3
      have h4 := toLp_ge y
      have h5 : R₀ / t < ‖y‖ := hR.trans_lt hy
      rw [div_lt_iff₀ ht] at h5
      nlinarith
    rw [fU, h1, mul_zero]
  exact ⟨R, (fU_cont Δ t f).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) fun y hy => hs y (by rwa [mem_closedBall_zero_iff, not_le] at hy)), hs⟩

/-- 磨光后的场对试验函数的积分，换到单位尺度。 -/
lemma Tm_unit (D : CD) (hℓ : 0 < ℓ) (φ : Field R3) (f : 𝓢(R3, ℝ)) : Tm ρ ha φ f = ∫ y : E3, Xm ha D ρ ℓ φ y * fU D.Δ (a * ℓ) f y := by
  have ht : 0 < a * ℓ := by positivity
  rw [Tm_apply, int_scale ht, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  unfold Xm fU
  have h1 : (a * ℓ) ^ D.Δ * (a * ℓ) ^ (3 - D.Δ) = (a * ℓ) ^ 3 := by
    rw [← Real.rpow_add ht, ← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [← h1]; ring

/-- **矩的界换回原来的尺度，得一致紧性。** -/
lemma cut_tight (D : CD) (hℓ : 0 < ℓ) {Q : Measure (Field R3)} [IsProbabilityMeasure Q] {Bt : ℝ} (h : ∫⁻ φ, (∫⁻ y, ENNReal.ofReal (|Xm ha D ρ ℓ φ y| * ww7 y)) ∂Q ≤ ENNReal.ofReal Bt) {N : ℕ} (hN : 0 < N) :
    (Q.map (Tm ρ ha)) (FieldBorel.KK R3 7 N)ᶜ ≤ ENNReal.ofReal ((a * ℓ) ^ (3 : ℕ) * ((a * ℓ) ^ D.Δ)⁻¹ * (min 1 (a * ℓ)) ^ (-(7 : ℝ)) * Bt * 2 ^ 7 / N) := by
  have ht : 0 < a * ℓ := by positivity
  set t := a * ℓ with htd
  set κ := min 1 t with hκ
  have hκ0 : 0 < κ := lt_min one_pos ht
  set c := t ^ (3 : ℕ) * (t ^ D.Δ)⁻¹ * κ ^ (-(7 : ℝ)) with hc
  have hc0 : 0 ≤ c := by have := Real.rpow_pos_of_pos ht D.Δ; have := Real.rpow_pos_of_pos hκ0 (-(7 : ℝ)); positivity
  have hsm : Measurable (Function.uncurry (ρ.smear ha)) := smear_meas ρ ha
  refine WeakConv.tight_of_int (Q := Q) (Tm_meas ρ ha) (Ψ := ρ.smear ha) hsm (DD := fun f y => f y) (c := 2 ^ 7) (B := c * Bt) (q := 7) (by positivity) (m := 7)
    (fun φ f => ?_) (fun f y => ?_) ?_ hN
  · rw [Tm_apply]
    refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => abs_mul _ _)))
  · have := WeakConv.P_decay 7 f y
    exact_mod_cast this
  · have h1 : ∀ φ, ∫⁻ x, ENNReal.ofReal (|ρ.smear ha φ x| * (1 + ‖x‖) ^ (-(7 : ℝ))) ≤ ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (|Xm ha D ρ ℓ φ y| * ww7 y) := fun φ => by
      have m0 : Measurable fun x : R3 => (1 + ‖x‖) ^ (-(7 : ℝ)) := (measurable_norm.const_add 1).pow_const _
      have m1 : Measurable fun x : R3 => ENNReal.ofReal (|ρ.smear ha φ x| * (1 + ‖x‖) ^ (-(7 : ℝ))) :=
        ((continuous_abs.measurable.comp (smear_cont ρ ha φ).measurable).mul m0).ennreal_ofReal
      have m2 : Measurable fun y : E3 => ENNReal.ofReal (|Xm ha D ρ ℓ φ y| * ww7 y) := ((continuous_abs.comp (Xm_cont ha φ)).mul ww7_cont).measurable.ennreal_ofReal
      have hκ7 := Real.rpow_pos_of_pos hκ0 (-(7 : ℝ))
      have htΔ := Real.rpow_pos_of_pos ht D.Δ
      rw [lint_scale ht m1, hc, mul_assoc, ENNReal.ofReal_mul (by positivity), mul_assoc, ← lintegral_const_mul _ m2]
      refine mul_le_mul_right (lintegral_mono fun y => ?_) _
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : ρ.smear ha φ (t • WithLp.toLp 2 y) = (t ^ D.Δ)⁻¹ * Xm ha D ρ ℓ φ y := by
        show _ = _ * (t ^ D.Δ * _); rw [← mul_assoc, inv_mul_cancel₀ htΔ.ne', one_mul]
      have e2 : κ * (1 + ‖y‖) ≤ 1 + ‖t • (WithLp.toLp 2 y : R3)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        have k1 : κ ≤ 1 := min_le_left _ _
        have k2 : κ * ‖y‖ ≤ t * ‖(WithLp.toLp 2 y : R3)‖ := mul_le_mul (min_le_right _ _) (toLp_ge y) (norm_nonneg _) ht.le
        linarith
      have e3 : (1 + ‖t • (WithLp.toLp 2 y : R3)‖) ^ (-(7 : ℝ)) ≤ κ ^ (-(7 : ℝ)) * ww7 y := by
        rw [ww7, ← Real.mul_rpow hκ0.le (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) e2 (by norm_num)
      rw [e1, abs_mul, abs_of_pos (inv_pos.2 htΔ)]
      calc (t ^ D.Δ)⁻¹ * |Xm ha D ρ ℓ φ y| * (1 + ‖t • (WithLp.toLp 2 y : R3)‖) ^ (-(7 : ℝ)) ≤ (t ^ D.Δ)⁻¹ * |Xm ha D ρ ℓ φ y| * (κ ^ (-(7 : ℝ)) * ww7 y) :=
            mul_le_mul_of_nonneg_left e3 (by positivity)
        _ = _ := by ring
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hc0]
    exact mul_le_mul_right h _

/-- 截断测度的特征泛函就是有限区域的临界测度的特征泛函。 -/
lemma cut_char (hρ : RhoOf s.D ρ ℓ) (hℓ : 0 < ℓ) (hr : Rad (s.D.g : E3 → ℝ)) (hn : s.D.Nrm) (Ba : Bare v ρ ℓ ha g m) {χ : IRCutoff R3} {δ DD Mx : ℝ} (H : Prof χ.toFun δ DD Mx)
    {b : ℝ} (hb : 0 < b) {μ : Measure (Field R3)} (hμ : IsFractionalGaussian s.D.Δ μ) {G : Gm s} {w : V0d v G} (hR : (G.M : ℝ) + 1 ≤ G.Rg) (hDD : b / (a * ℓ) * DD ≤ G.M)
    (hV : ∀ x, w.V0 x = Vw v.P s.odd (thb χ.toFun (b / (a * ℓ))) (v.gk 0) (v.μk 0) (v.ck 0) x) {f : 𝓢(R3, ℝ)} {R : ℕ} (T : Tst (fU s.D.Δ (a * ℓ) f) R) (hRM : (R : ℝ) ≤ G.M) :
    ∫ φ : Field R3, Complex.exp (φ f * Complex.I) ∂((μ.tilted fun φ => -action s.D.Δ ρ χ ha b g m φ).map (Tm ρ ha)) = ∫ φ, Complex.exp (Complex.I * (ell (fU s.D.Δ (a * ℓ) f) φ : ℂ)) ∂(Md.gib w.vb) := by
  have ht : 0 < a * ℓ := by positivity
  have hβ : 0 < b / (a * ℓ) := by positivity
  set A := action s.D.Δ ρ χ ha b g m with hAd
  have hAm : Measurable A := action_meas ρ ha χ s.D.Δ b g m
  have hAi : Integrable (fun φ => Real.exp (-A φ)) μ := by
    have := hμ.1
    exact CutMeas.exp_int ρ ha χ hb s.D.Δ (Ba.gpos ha hℓ) m
  have hAe : ∀ φ, A φ = ∫ y, thb χ.toFun (b / (a * ℓ)) y * qf (v.gk 0) (v.μk 0) (v.ck 0) (Xm ha s.D ρ ℓ φ y) := fun φ => Ba.act ha hℓ χ hb φ
  have hs : ∀ y : E3, (G.M : ℝ) < ‖y‖ → thb χ.toFun (b / (a * ℓ)) y = 0 := fun y hy => H.thb_zero hβ (hDD.trans_lt hy)
  have hF : Continuous (Function.uncurry fun (y : E3) (t : ℝ) => t * fU s.D.Δ (a * ℓ) f y) := continuous_snd.mul ((fU_cont _ _ f).comp continuous_fst)
  have law := link_law (m := G.md) (v := w.vb) (θ := thb χ.toFun (b / (a * ℓ))) ha rfl hρ hℓ hr hn hμ (by show (G.M : ℝ) < G.Rg; linarith) (H.thb_cont _) hs hV hAm hAi hAe hF (isCompact_closedBall (0 : E3) R)
    (fun y hy t => by rw [mem_closedBall_zero_iff, not_le] at hy; show t * _ = 0; rw [T.supp y hy, mul_zero])
    (fun y hy => by rw [mem_closedBall_zero_iff] at hy; show ‖y‖ < G.Rg; linarith)
  have hE : Continuous fun z : ℝ => Complex.exp (z * Complex.I) := by fun_prop
  have hE2 : Continuous fun φ : Field R3 => Complex.exp (φ f * Complex.I) := WeakConv.cexp_cont f
  rw [integral_map (Tm_meas ρ ha).aemeasurable hE2.aestronglyMeasurable]
  simp only [Tm_unit ha s.D hℓ]
  have m1 := obs_meas1 ha (D := s.D) (ρ := ρ) (ℓ := ℓ) hF
  have m2 := obs_meas2 hF
  have e1 := integral_map (μ := μ.tilted fun φ => -A φ) m1.aemeasurable (f := fun z : ℝ => Complex.exp (z * Complex.I)) hE.aestronglyMeasurable
  have e2 := integral_map (μ := Md.gib w.vb) m2.aemeasurable (f := fun z : ℝ => Complex.exp (z * Complex.I)) hE.aestronglyMeasurable
  refine e1.symm.trans ((congrArg (fun ν => ∫ z : ℝ, Complex.exp (z * Complex.I) ∂ν) law).trans (e2.trans ?_))
  exact integral_congr_ae (ae_of_all _ fun φ => by beta_reduce; rw [mul_comm]; rfl)

/-- **定理 F。** 紫外截断 `a` 固定，裸参数在临界面上（由 `Bare` 与流 `v` 表示）。红外截断 `b → ∞` 时，[1] 的截断测度在 `𝒮'(ℝ³)` 上弱收敛，
极限 `ν₀` 与红外截断函数 `χ`、与 `b → ∞` 的方式无关。 -/
theorem theorem_F_weak (h : HΔ s) (S : SM v) {η : ℝ} {mw : ℕ} (M : SMw v η mw) (hN : 2 ≤ s.N) (I : InsD v)
    (hρ : RhoOf s.D ρ ℓ) (hℓ : 0 < ℓ) (hn : s.D.Nrm) (Ba : Bare v ρ ℓ ha g m) (χ₀ : IRCutoff R3) :
    ∃ ν₀ : Measure (Field R3), IsProbabilityMeasure ν₀ ∧ ∀ (χ : IRCutoff R3) (b : ℕ → ℝ), (∀ n, 0 < b n) → Tendsto b atTop atTop →
      ∀ ν : ℕ → Measure (Field R3), (∀ n, IsCutoffMeasure s.D.Δ ρ χ ha (b n) g m (ν n)) → WeakLim ν atTop ν₀ := by
  classical
  have hr := h.rad
  have ht : 0 < a * ℓ := by positivity
  -- 特征泛函的极限
  have hc : ∀ f : 𝓢(R3, ℝ), ∃ c : ℂ, HasCompactSupport f → ∃ R : ℕ, Tst (fU s.D.Δ (a * ℓ) f) R ∧ ∀ (cM cu : ℝ), 0 ≤ cu → ∀ (g : ℕ → Gm s) (w : ∀ n, V0d v (g n)), (∀ n, GmB (g n) (w n) cM cu) →
      (∀ n, ((g n).ρ₀ : ℝ) ^ (0.76 : ℝ) < (s.L : ℝ) ^ ((g n).J + 1)) → Tendsto (fun n => ((g n).ρ₀ : ℝ)) atTop atTop →
      Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (ell (fU s.D.Δ (a * ℓ) f) φ : ℂ)) ∂(Md.gib (w n).vb)) atTop (𝓝 c) := fun f => by
    by_cases hf : HasCompactSupport f
    · obtain ⟨R, T⟩ := fU_tst s.D.Δ ht hf
      obtain ⟨c, hc⟩ := theorem_F_char h S M hN I T
      exact ⟨c, fun _ => ⟨R, T, hc⟩⟩
    · exact ⟨0, fun h => absurd h hf⟩
  choose c hc using hc
  -- 每一列都收敛，极限的特征泛函是 `c`
  have key : ∀ (χ : IRCutoff R3) (b : ℕ → ℝ), (∀ n, 0 < b n) → Tendsto b atTop atTop → ∀ ν : ℕ → Measure (Field R3), (∀ n, IsCutoffMeasure s.D.Δ ρ χ ha (b n) g m (ν n)) →
      ∃ ν₀ : Measure (Field R3), IsProbabilityMeasure ν₀ ∧ WeakLim ν atTop ν₀ ∧ ∀ f ∈ {f : 𝓢(R3, ℝ) | HasCompactSupport f}, ∫ φ : Field R3, Complex.exp (φ f * Complex.I) ∂ν₀ = c f := by
    intro χ b hb hbt ν hν
    obtain ⟨δ, DD, Mx, H⟩ := prof_of χ
    obtain ⟨cM, cu, β₀, c₁, hcu, hβ₀, hc₁, hreg⟩ := ex_region H v
    obtain ⟨b₀, Bt, hBt⟩ := cut_mom ha h S M hN I hρ hℓ hr hn Ba χ
    choose μ T hμ hTm hT hprob hνe using hν
    have hTe : ∀ n, T n = Tm ρ ha := fun n => funext fun φ => ContinuousLinearMap.ext fun f => (hT n φ f).trans (Tm_apply ρ ha φ f).symm
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hbt.eventually_ge_atTop (max b₀ (β₀ * (a * ℓ))))
    -- 从 `n₀` 开始
    have hb1 : ∀ n, b₀ ≤ b (n + n₀) := fun n => (le_max_left _ _).trans (hn₀ _ (by omega))
    have hb2 : ∀ n, β₀ ≤ b (n + n₀) / (a * ℓ) := fun n => by rw [le_div_iff₀ ht]; exact (le_max_right _ _).trans (hn₀ _ (by omega))
    choose G w hGB hJ hcρ hDD hV using fun n => hreg _ (hb2 n)
    have hbt' : Tendsto (fun n => b (n + n₀)) atTop atTop := hbt.comp (tendsto_add_atTop_nat n₀)
    have hβt : Tendsto (fun n => b (n + n₀) / (a * ℓ)) atTop atTop := hbt'.atTop_div_const ht
    have hρt : Tendsto (fun n => ((G n).ρ₀ : ℝ)) atTop atTop := tendsto_atTop_mono hcρ (hβt.const_mul_atTop hc₁)
    have := fun n => hprob (n + n₀)
    have hq : ∀ n, IsProbabilityMeasure ((μ (n + n₀)).tilted fun φ => -action s.D.Δ ρ χ ha (b (n + n₀)) g m φ) := fun n => by
      have := (hμ (n + n₀)).1
      exact isProbabilityMeasure_tilted (CutMeas.exp_int ρ ha χ (hb _) s.D.Δ (Ba.gpos ha hℓ) m)
    obtain ⟨ν₀, p1, p2, p3⟩ := WeakConv.weak_of_char (ν := fun n => ν (n + n₀)) (D := {f : 𝓢(R3, ℝ) | HasCompactSupport f}) (c := c) (fun ε hε => by
        -- 一致紧
        set C := (a * ℓ) ^ (3 : ℕ) * ((a * ℓ) ^ s.D.Δ)⁻¹ * (min 1 (a * ℓ)) ^ (-(7 : ℝ)) * Bt * 2 ^ 7 with hC
        have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal (C / N)) atTop (𝓝 0) := by
          have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat C)
          rwa [ENNReal.ofReal_zero] at this
        obtain ⟨N, hN1, hN2⟩ := ((h1.eventually_le_const hε).and (eventually_gt_atTop 0)).exists
        refine ⟨7, N, fun n => ?_⟩
        have := hq n
        rw [hνe, hTe]
        exact (cut_tight ha s.D hℓ (hBt _ (hb _) (hb1 n) _ (hμ _)) hN2).trans hN1) cs_dense (fun f hf => by
        obtain ⟨R, T', hT'⟩ := hc f hf
        have h1 := hT' cM cu hcu G w hGB hJ hρt
        refine h1.congr' ?_
        filter_upwards [hρt.eventually_ge_atTop (R : ℝ)] with n hnR
        have hρM : ((G n).ρ₀ : ℝ) ≤ (G n).M := by exact_mod_cast (G n).hM
        beta_reduce
        rw [hνe, hTe]
        exact (cut_char ha hρ hℓ hr hn Ba H (hb _) (hμ _) (hGB n).hR (hDD n) (hV n) T' (hnR.trans hρM)).symm)
    refine ⟨ν₀, p1, fun F => ?_, p3⟩
    exact (tendsto_add_atTop_iff_nat (f := fun n => ∫ φ, F φ ∂(ν n)) n₀).1 (p2 F)
  -- 取一列，再用唯一性
  have hΔ0 : 0 < s.D.Δ := by linarith [s.Δ1]
  have hΔ1 : 2 * s.D.Δ ≤ Module.finrank ℝ R3 := by have := h.Δ34; rw [show Module.finrank ℝ R3 = 3 by simp]; push_cast; linarith
  obtain ⟨μ₀, hμ₀⟩ := exists_fractional (E := R3) hΔ0 hΔ1
  have hn1 : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  obtain ⟨ν₀, p1, -, p3⟩ := key χ₀ (fun n => (n : ℝ) + 1) hn1 (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) _
    fun n => exists_cutoff ρ ha χ₀ (hn1 n) hμ₀ (Ba.gpos ha hℓ) m
  refine ⟨ν₀, p1, fun χ b hb hbt ν hν => ?_⟩
  obtain ⟨ν₁, q1, q2, q3⟩ := key χ b hb hbt ν hν
  have : ν₁ = ν₀ := WeakConv.ext_dense cs_dense fun f hf => (q3 f hf).trans (p3 f hf).symm
  rwa [this] at q2

end FC

end Flow

end ConformalPhi4
