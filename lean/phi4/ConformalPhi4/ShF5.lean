/-
引理 15.12：未揭示的部分的二阶矩。
-/
import ConformalPhi4.ShF4

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm} {g : Sm} (hg : Cs g)

lemma GQ_mono {F F' : Finset Blk} (h : F ⊆ F') {G : Blk → ℝ} (hG : GQ s F' g G) : GQ s F g G := ⟨hG.1, fun Q hQ => hG.2 Q (h hQ)⟩

/-- 终块只依赖已揭示的噪声。 -/
lemma fin_stab {S : Strat (s.alg b).C} {σ τ : (s.alg b).C → Yc} (h : ∀ c ∈ Ef S σ, σ c = τ c) : Ef S τ = Ef S σ ∧ fin' S τ = fin' S σ := by
  have h1 : Ef S τ = Ef S σ := finA_stab _ _ h
  have h2 : Ωf S τ = Ωf S σ := by
    unfold Ωf; rw [h1]; unfold Alg.Ω; rw [bad_dep h]
  exact ⟨h1, by unfold fin'; rw [h2]⟩

/-- 响应的总量。 -/
noncomputable def Ut (v : VB s) (b : Sm) (G : Blk → ℝ) (σ : (s.alg b).C → Yc) : ℝ := cU v * ∑ Q ∈ (fin' (St b (K0 s)) σ).filter (fun Q => 1 ≤ Q.lev), aQ s G Q

lemma cU_nonneg (S : SM v) : 0 ≤ cU v := by
  have hA := A0_nonneg v; have hβ := v.se.β_nonneg
  have h1 : 0 ≤ s1 s := by
    unfold s1 CA; have := S.Am0; have := s.ϱ1; have := s.L0; have h2 : 0 < CΦ s.L s.N := CΦ_pos (A := s.alg 0) (N := s.N)
    positivity
  unfold cU; positivity

lemma Ut_nonneg (S : SM v) {G : Blk → ℝ} (h : ∀ Q, 0 ≤ G Q) (σ : (s.alg b).C → Yc) : 0 ≤ Ut v b G σ :=
  mul_nonneg (cU_nonneg S) (Finset.sum_nonneg fun Q _ => aQ_nonneg h Q)

lemma Ut_meas (G : Blk → ℝ) : Measurable (Ut v b G) := by
  have h : Ut v b G = fun σ => cU v * ∑ Q ∈ s.Cl.filter (fun Q => 1 ≤ Q.lev), {σ | Q ∈ fin' (St b (K0 s)) σ}.indicator (fun _ => aQ s G Q) σ := by
    funext σ
    unfold Ut
    congr 1
    have e : (fin' (St b (K0 s)) σ).filter (fun Q => 1 ≤ Q.lev) = (s.Cl.filter fun Q => 1 ≤ Q.lev).filter fun Q => Q ∈ fin' (St b (K0 s)) σ := by
      ext Q; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨fin_sub b (K0 s) σ h1, h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    rw [e, Finset.sum_filter]
    exact Finset.sum_congr rfl fun Q _ => by rw [Set.indicator_apply]; exact if_congr Iff.rfl rfl rfl
  rw [h]
  exact (Finset.measurable_sum _ fun Q _ => measurable_const.indicator (fin_ms b (K0 s) Q)).const_mul _

variable (b g) in
/-- 未揭示的部分。 -/
noncomputable def Yu (σ : (s.alg b).C → Yc) : ℝ := YA b g (Ef (St b (K0 s)) σ)ᶜ σ

lemma Yu_meas : Measurable (Yu (s := s) b g) :=
  Reveal.fin_meas (S := St b (K0 s)) (f := fun E σ => YA b g Eᶜ σ) (fun _ => YA_meas _) (Fintype.card (s.alg b).C) ∅

/-- 全空间上的指数矩。 -/
theorem Yu_exp (S : SM v) (hN : 2 ≤ s.N) {G : Blk → ℝ} (hG : GQ s s.Cl g G) (ha : ∀ Q ∈ s.Cl, 1 ≤ Q.lev → aQ s G Q ≤ 1) :
    ∫⁻ σ, ENNReal.ofReal (Real.exp (Yu b g σ - Ut v b G σ)) * v.W0 b σ ∂(μC b) ≤ ENNReal.ofReal (Real.exp (‖s.D.Fs hg‖ ^ 2 / 2)) * ∫⁻ σ, v.W0 b σ ∂(μC b) := by
  have hWm : Measurable (v.W0 b) := (v.W0_wt b).meas
  have hUm := Ut_meas (v := v) (b := b) G
  set H : Finset (s.alg b).C → ((s.alg b).C → Yc) → ℝ≥0∞ := fun A σ => ENNReal.ofReal (Real.exp (YA b g Aᶜ σ - Ut v b G σ)) * v.W0 b σ with hH
  have hHm : ∀ A : Finset (s.alg b).C, Measurable (H A) := fun A => (((YA_meas _).sub hUm).exp.ennreal_ofReal).mul hWm
  have h1 : ∫⁻ σ, H (Ef (St b (K0 s)) σ) σ ∂(μC b) = ∫⁻ σ, (∫⋯∫⁻_(Ef (St b (K0 s)) σ)ᶜ, H (Ef (St b (K0 s)) σ) ∂fun _ => γY) σ ∂(μC b) :=
    tower (S := St b (K0 s)) hHm (Fintype.card (s.alg b).C) ∅
  have h2 : ∫⁻ σ, v.W0 b σ ∂(μC b) = ∫⁻ σ, Zm (v.W0 b) (Ef (St b (K0 s)) σ) σ ∂(μC b) :=
    tower (S := St b (K0 s)) (G := fun _ => v.W0 b) (fun _ => hWm) (Fintype.card (s.alg b).C) ∅
  refine le_trans (le_of_eq h1) ?_
  rw [h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun σ => ?_
  have hsub := fin_sub b (K0 s) σ
  have h3 := cexp (v := v) hg S hN σ (GQ_mono hsub hG) fun Q hQ hk => ha Q (hsub hQ) hk
  have hU : ∀ y : ∀ _ : ((Ef (St b (K0 s)) σ)ᶜ : Finset (s.alg b).C), Yc, Ut v b G (Function.updateFinset σ (Ef (St b (K0 s)) σ)ᶜ y) = Ut v b G σ := fun y => by
    unfold Ut; rw [(fin_stab (S := St b (K0 s)) (σ := σ) (τ := Function.updateFinset σ (Ef (St b (K0 s)) σ)ᶜ y) fun c hc => by
      rw [Function.updateFinset, dif_neg (by simpa using hc)]).2]
  show (∫⋯∫⁻_(Ef (St b (K0 s)) σ)ᶜ, (fun τ => ENNReal.ofReal (Real.exp (YA b g (Ef (St b (K0 s)) σ)ᶜ τ - Ut v b G τ)) * v.W0 b τ) ∂fun _ => γY) σ ≤ _ * Zm (v.W0 b) (Ef (St b (K0 s)) σ) σ
  have h4 : (∫⋯∫⁻_(Ef (St b (K0 s)) σ)ᶜ, (fun τ => ENNReal.ofReal (Real.exp (YA b g (Ef (St b (K0 s)) σ)ᶜ τ - Ut v b G τ)) * v.W0 b τ) ∂fun _ => γY) σ =
      ENNReal.ofReal (Real.exp (-Ut v b G σ)) * (∫⋯∫⁻_(Ef (St b (K0 s)) σ)ᶜ, (fun τ => ENNReal.ofReal (Real.exp (YA b g (Ef (St b (K0 s)) σ)ᶜ τ)) * v.W0 b τ) ∂fun _ => γY) σ := by
    unfold lmarginal
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    beta_reduce
    rw [hU y, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3; ring
  rw [h4]
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  unfold Ut; ring

/-- 逐点：`y² ≤ 2U² + 2K² + 16 e^{-K/2}(e^{y-U} + e^{-y-U})`。 -/
lemma sq_exp {y U K : ℝ} (hU : 0 ≤ U) (hK : 0 ≤ K) : y ^ 2 ≤ 2 * U ^ 2 + 2 * K ^ 2 + 16 * Real.exp (-K / 2) * (Real.exp (y - U) + Real.exp (-y - U)) := by
  set T := |y| - U with hT
  have h1 : Real.exp T ≤ Real.exp (y - U) + Real.exp (-y - U) := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hT, h]; linarith [Real.exp_pos (-y - U)]
    · rw [hT, h]; linarith [Real.exp_pos (y - U)]
  have h2 : 16 * Real.exp (-K / 2) * Real.exp T ≤ 16 * Real.exp (-K / 2) * (Real.exp (y - U) + Real.exp (-y - U)) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h0 : 0 ≤ 16 * Real.exp (-K / 2) * Real.exp T := by positivity
  refine le_trans ?_ (add_le_add le_rfl h2)
  rw [← sq_abs, show |y| = T + U by rw [hT]; ring]
  have h3 : (T + U) ^ 2 ≤ 2 * U ^ 2 + 2 * T ^ 2 := by nlinarith [sq_nonneg (T - U)]
  rcases le_or_gt T 0 with h4 | h4
  · have : (T + U) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by rw [hT]; linarith [abs_nonneg y]) (by linarith) 2
    nlinarith [sq_nonneg K, sq_nonneg U]
  rcases le_or_gt T K with h5 | h5
  · have : T ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ h4.le h5 2
    linarith
  · have h6 : T ^ 2 ≤ 8 * Real.exp (T / 2) := by
      have := Real.quadratic_le_exp_of_nonneg (x := T / 2) (by linarith)
      nlinarith
    have h7 : Real.exp (T / 2) ≤ Real.exp (-K / 2) * Real.exp T := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have : 0 ≤ K ^ 2 := sq_nonneg K
    linarith

lemma Cs.neg' (hg : Cs g) : Cs (-g) := by
  have : ((-g : Sm) : E3 → ℝ) = -(g : E3 → ℝ) := rfl
  unfold Cs; rw [this]; exact HasCompactSupport.neg hg

lemma GQ_neg {F : Finset Blk} {G : Blk → ℝ} (hG : GQ s F g G) : GQ s F (-g) G := ⟨hG.1, fun Q hQ hk x hx l hl y hy => by
  rw [map_neg]; show |-(pw l g : E3 → ℝ) y| ≤ _; rw [abs_neg]; exact hG.2 Q hQ hk x hx l hl y hy⟩

lemma Yu_neg (σ : (s.alg b).C → Yc) : Yu b (-g) σ = -Yu b g σ := by
  unfold Yu YA
  rw [← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => neg_mul _ _)

lemma Fs_neg {D : CD} {g : Sm} (hg : Cs g) : ‖D.Fs (Cs.neg' hg)‖ = ‖D.Fs hg‖ := by
  have : D.Fs (Cs.neg' hg) = -D.Fs hg := by
    refine Lp.ext ?_
    filter_upwards [(D.Fv_mem (sm_m (-g)) (sm_i (Cs.neg' hg))).coeFn_toLp, (D.Fv_mem (sm_m g) (sm_i hg)).coeFn_toLp, Lp.coeFn_neg (D.Fs hg)] with p h1 h2 h3
    rw [h3, Pi.neg_apply]
    rw [show D.Fs (Cs.neg' hg) p = _ from h1, show D.Fs hg p = _ from h2]
    unfold CD.Fv
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => neg_mul _ _)
  rw [this, norm_neg]

/-- **未揭示的部分的二阶矩**，对任意不超过 `W₀` 的权。 -/
theorem Yu_sq (S : SM v) (hN : 2 ≤ s.N) {G : Blk → ℝ} (hG : GQ s s.Cl g G) (ha : ∀ Q ∈ s.Cl, 1 ≤ Q.lev → aQ s G Q ≤ 1)
    {W : ((s.alg b).C → Yc) → ℝ≥0∞} (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ σ, ENNReal.ofReal (Yu b g σ ^ 2) * W σ ∂(μC b) ≤ ∫⁻ σ, ENNReal.ofReal (2 * Ut v b G σ ^ 2 + 2 * K ^ 2) * W σ ∂(μC b) +
      ENNReal.ofReal (32 * Real.exp (-K / 2) * Real.exp (‖s.D.Fs hg‖ ^ 2 / 2)) * ∫⁻ σ, v.W0 b σ ∂(μC b) := by
  have hUm := Ut_meas (v := v) (b := b) G
  have hYm := Yu_meas (s := s) (b := b) (g := g)
  have hWm := hW.meas
  have hV := (v.W0_wt b).meas
  set c := 16 * Real.exp (-K / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have m1 : Measurable fun σ => ENNReal.ofReal (2 * Ut v b G σ ^ 2 + 2 * K ^ 2) * W σ := (((hUm.pow_const 2).const_mul 2).add_const _).ennreal_ofReal.mul hWm
  have m2 : Measurable fun σ => ENNReal.ofReal (Real.exp (Yu b g σ - Ut v b G σ)) * v.W0 b σ := (hYm.sub hUm).exp.ennreal_ofReal.mul hV
  have e1 := Yu_exp (v := v) (b := b) hg S hN hG ha
  have e2 := Yu_exp (v := v) (b := b) (Cs.neg' hg) S hN (GQ_neg hG) ha
  rw [Fs_neg hg] at e2
  have h1 : ∀ σ, ENNReal.ofReal (Yu b g σ ^ 2) * W σ ≤ ENNReal.ofReal (2 * Ut v b G σ ^ 2 + 2 * K ^ 2) * W σ +
      (ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (Yu b g σ - Ut v b G σ)) * v.W0 b σ) + ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (Yu b (-g) σ - Ut v b G σ)) * v.W0 b σ)) := fun σ => by
    have h2 := sq_exp (y := Yu b g σ) (Ut_nonneg (b := b) S hG.1 σ) hK
    rw [Yu_neg]
    set E1 := Real.exp (Yu b g σ - Ut v b G σ); set E2 := Real.exp (-Yu b g σ - Ut v b G σ)
    have h3 : (0 : ℝ) ≤ E1 := (Real.exp_pos _).le
    have h4 : (0 : ℝ) ≤ E2 := (Real.exp_pos _).le
    calc _ ≤ ENNReal.ofReal ((2 * Ut v b G σ ^ 2 + 2 * K ^ 2) + c * (E1 + E2)) * W σ := mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _
      _ = ENNReal.ofReal (2 * Ut v b G σ ^ 2 + 2 * K ^ 2) * W σ + ENNReal.ofReal c * ((ENNReal.ofReal E1 + ENNReal.ofReal E2) * W σ) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul, ENNReal.ofReal_mul hc0, ENNReal.ofReal_add h3 h4, mul_assoc]
      _ ≤ ENNReal.ofReal (2 * Ut v b G σ ^ 2 + 2 * K ^ 2) * W σ + ENNReal.ofReal c * ((ENNReal.ofReal E1 + ENNReal.ofReal E2) * v.W0 b σ) :=
        add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right (hle σ) _) _)
      _ = _ := by rw [add_mul, mul_add]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left m1, lintegral_add_left (m2.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine add_le_add le_rfl ((add_le_add (mul_le_mul_right e1 _) (mul_le_mul_right e2 _)).trans (le_of_eq ?_))
  have e3 : ENNReal.ofReal (32 * Real.exp (-K / 2) * Real.exp (‖s.D.Fs hg‖ ^ 2 / 2)) = ENNReal.ofReal 2 * (ENNReal.ofReal c * ENNReal.ofReal (Real.exp (‖s.D.Fs hg‖ ^ 2 / 2))) := by
    rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; rw [hc]; ring
  rw [e3, ENNReal.ofReal_ofNat]; ring

end

end FC

end Flow

end ConformalPhi4
