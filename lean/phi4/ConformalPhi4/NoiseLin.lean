/-
噪声的线性泛函：`lin` 是部分和的 `L¹` 极限，所以可加、与场的取值和积分一致。
-/
import ConformalPhi4.GaussField

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

namespace LS

variable (g : LS)

lemma tail_lim : Tendsto (fun n => g.S - g.s n) atTop (𝓝 0) := by
  have := (tendsto_const_nhds (x := g.S)).sub g.s_lim
  rwa [sub_self] at this

/-- 部分和之差的 `L¹` 范数。 -/
lemma p_L1 {m n : ℕ} (h : m ≤ n) {δ : ℝ} (hδ : 0 < δ) (h1 : g.S - g.s m ≤ δ ^ 2) :
    ∫⁻ x, ‖g.p n x - g.p m x‖ₑ ∂(stdγ ℕ) ≤ ENNReal.ofReal (4 * δ) := by
  simp only [← g.p_sub h]
  refine FS.abs_le _ hδ ?_
  rw [ic_norm' g h]; linarith [g.s_le n]

lemma lin_L1' {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (h1 : g.S - g.s m ≤ δ ^ 2) :
    ∫⁻ x, ‖g.lin x - g.p m x‖ₑ ∂(stdγ ℕ) ≤ ENNReal.ofReal (4 * δ) := by
  have h2 : ∀ᵐ x ∂(stdγ ℕ), ‖g.lin x - g.p m x‖ₑ = liminf (fun j => ‖g.p (g.N j) x - g.p m x‖ₑ) atTop := by
    filter_upwards [g.ae_Con] with x hx
    exact (((g.lin_lim hx).sub_const _).enorm.liminf_eq).symm
  rw [lintegral_congr_ae h2]
  refine (lintegral_liminf_le fun j => ((g.p_meas _).sub (g.p_meas _)).enorm).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [g.N_mono.tendsto_atTop.eventually_ge_atTop m] with j hj
  exact g.p_L1 hj hδ h1

/-- **部分和在 `L¹` 中收敛到 `lin`。** -/
theorem lin_L1 : Tendsto (fun n => ∫⁻ x, ‖g.lin x - g.p n x‖ₑ ∂(stdγ ℕ)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε'
  · exact ⟨0, fun _ _ => le_top⟩
  · have h0 := ENNReal.toReal_pos hε.ne' hε'
    have h1 := g.tail_lim.eventually_le_const (show (0 : ℝ) < (ε.toReal / 4) ^ 2 by positivity)
    obtain ⟨n₀, hn⟩ := eventually_atTop.1 h1
    refine ⟨n₀, fun n hn' => (g.lin_L1' (by positivity) (hn n hn')).trans ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num), ENNReal.ofReal_toReal hε']

/-- 沿任何子列的几乎处处极限就是 `lin`。 -/
theorem lin_ae {X : (ℕ → ℝ) → ℝ} {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (h : ∀ᵐ x ∂(stdγ ℕ), Tendsto (fun j => g.p (M j) x) atTop (𝓝 (X x))) : ∀ᵐ x ∂(stdγ ℕ), X x = g.lin x := by
  have h1 : ∫⁻ x, ‖g.lin x - X x‖ₑ ∂(stdγ ℕ) = 0 := by
    have h2 : ∀ᵐ x ∂(stdγ ℕ), ‖g.lin x - X x‖ₑ = liminf (fun j => ‖g.lin x - g.p (M j) x‖ₑ) atTop := by
      filter_upwards [h] with x hx
      exact ((tendsto_const_nhds.sub hx).enorm.liminf_eq).symm
    rw [lintegral_congr_ae h2]
    refine le_antisymm ((lintegral_liminf_le fun j => (g.lin_meas.sub (g.p_meas _)).enorm).trans (le_of_eq ?_)) zero_le
    exact (g.lin_L1.comp hM).liminf_eq
  have hm : AEMeasurable X (stdγ ℕ) := aemeasurable_of_tendsto_metrizable_ae _ (fun j => (g.p_meas (M j)).aemeasurable) h
  have hm' : AEMeasurable (fun x => ‖g.lin x - X x‖ₑ) (stdγ ℕ) := (g.lin_meas.aemeasurable.sub hm).enorm
  rw [lintegral_eq_zero_iff' hm'] at h1
  filter_upwards [h1] with x hx
  have h3 : g.lin x - X x = 0 := by simpa using hx
  linarith

/-- 由 `L¹` 极限的唯一性：部分和满足的线性关系对 `lin` 也成立。 -/
theorem lin_comb {f h : LS} {a b : ℝ} (e : ∀ n, g.c n = a * f.c n + b * h.c n) :
    ∀ᵐ x ∂(stdγ ℕ), g.lin x = a * f.lin x + b * h.lin x := by
  have hp : ∀ n x, g.p n x = a * f.p n x + b * h.p n x := fun n x => by
    simp only [p, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [e]; ring
  have h1 : ∀ n, ∫⁻ x, ‖g.lin x - (a * f.lin x + b * h.lin x)‖ₑ ∂(stdγ ℕ) ≤
      ∫⁻ x, ‖g.lin x - g.p n x‖ₑ ∂(stdγ ℕ) + (‖a‖ₑ * ∫⁻ x, ‖f.lin x - f.p n x‖ₑ ∂(stdγ ℕ) + ‖b‖ₑ * ∫⁻ x, ‖h.lin x - h.p n x‖ₑ ∂(stdγ ℕ)) := fun n => by
    have m1 : Measurable fun x => ‖g.lin x - g.p n x‖ₑ := (g.lin_meas.sub (g.p_meas n)).enorm
    have m2 : Measurable fun x => ‖f.lin x - f.p n x‖ₑ := (f.lin_meas.sub (f.p_meas n)).enorm
    have m3 : Measurable fun x => ‖h.lin x - h.p n x‖ₑ := (h.lin_meas.sub (h.p_meas n)).enorm
    rw [← lintegral_const_mul _ m2, ← lintegral_const_mul _ m3, ← lintegral_add_left (m2.const_mul _), ← lintegral_add_left m1]
    refine lintegral_mono fun x => ?_
    have e1 : g.lin x - (a * f.lin x + b * h.lin x) = (g.lin x - g.p n x) + -(a * (f.lin x - f.p n x) + b * (h.lin x - h.p n x)) := by rw [hp]; ring
    rw [e1]
    refine (enorm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [enorm_neg]
    refine (enorm_add_le _ _).trans (le_of_eq ?_)
    rw [enorm_mul, enorm_mul]
  have h2 : ∫⁻ x, ‖g.lin x - (a * f.lin x + b * h.lin x)‖ₑ ∂(stdγ ℕ) = 0 := by
    have t2 := ENNReal.Tendsto.const_mul f.lin_L1 (Or.inr (enorm_ne_top (x := a)))
    have t3 := ENNReal.Tendsto.const_mul h.lin_L1 (Or.inr (enorm_ne_top (x := b)))
    have t4 := g.lin_L1.add (t2.add t3)
    simp only [mul_zero, add_zero] at t4
    exact le_antisymm (ge_of_tendsto' t4 h1) zero_le
  have hm' : Measurable fun x => ‖g.lin x - (a * f.lin x + b * h.lin x)‖ₑ := (g.lin_meas.sub ((f.lin_meas.const_mul _).add (h.lin_meas.const_mul _))).enorm
  rw [lintegral_eq_zero_iff hm'] at h2
  filter_upwards [h2] with x hx
  have h3 : g.lin x - (a * f.lin x + b * h.lin x) = 0 := by simpa using hx
  linarith

/-- 二次指数矩。 -/
theorem lin_sq {lam : ℝ} (h0 : 0 ≤ lam) (h : lam * ‖g‖ ^ 2 ≤ 1 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (lam * g.lin x ^ 2)) ∂(stdγ ℕ) ≤ 2 := by
  have h2 : ∀ᵐ x ∂(stdγ ℕ), ENNReal.ofReal (Real.exp (lam * g.lin x ^ 2)) = liminf (fun j => ENNReal.ofReal (Real.exp (lam * g.p (g.N j) x ^ 2))) atTop := by
    filter_upwards [g.ae_Con] with x hx
    have := ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp (((g.lin_lim hx).pow 2).const_mul lam))
    exact this.liminf_eq.symm
  rw [lintegral_congr_ae h2]
  refine (lintegral_liminf_le fun j => ((((g.p_meas _).pow_const 2).const_mul lam).exp).ennreal_ofReal).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun j => ?_))
  have e : ∀ x, g.p (g.N j) x = Flow.FC.fin (Finset.range (g.N j)) g.c x := fun x => Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [e]
  refine Flow.FC.fin_sq _ _ h0 ((mul_le_mul_of_nonneg_left ?_ h0).trans h)
  rw [norm_sq]; exact g.s_le _

end LS

end Reveal

namespace Flow

namespace FC

open Reveal

namespace GF

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (G : GF H)

/-- 噪声的线性泛函 `ξ(v)`。 -/
noncomputable def Li (v : H) (ξ : Xc) : ℝ := (G.co v).lin ξ

lemma Li_meas (v : H) : Measurable (G.Li v) := (G.co v).lin_meas

lemma Li_comb (a b : ℝ) (v w : H) : ∀ᵐ ξ ∂(stdγ ℕ), G.Li (a • v + b • w) ξ = a * G.Li v ξ + b * G.Li w ξ :=
  LS.lin_comb _ fun n => by
    show ⟪G.b n, a • v + b • w⟫ = a * ⟪G.b n, v⟫ + b * ⟪G.b n, w⟫
    rw [inner_add_right, inner_smul_right, inner_smul_right]

lemma Li_sub (v w : H) : ∀ᵐ ξ ∂(stdγ ℕ), G.Li (v - w) ξ = G.Li v ξ - G.Li w ξ := by
  filter_upwards [G.Li_comb 1 (-1) v w] with ξ h
  rw [show v - w = (1 : ℝ) • v + (-1 : ℝ) • w by rw [one_smul, neg_one_smul, sub_eq_add_neg], h]; ring

lemma p_co (v : H) (n : ℕ) (ξ : Xc) : (G.co v).p n ξ = fin (Finset.range n) (fun n => ⟪G.b n, v⟫) ξ :=
  Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- 场在一点的导数是噪声的线性泛函。 -/
theorem pw_Li (l : List (Fin 3)) (x : E3) : ∀ᵐ ξ ∂(stdγ ℕ), (pw l (G.I ξ) : E3 → ℝ) x = G.Li ((G.K.Dw l).k x) ξ := by
  refine LS.lin_ae _ G.M_mono.tendsto_atTop ?_
  filter_upwards [G.ae_Dom] with ξ hξ
  simp only [p_co]; exact G.I_lim hξ l x

/-- 场的积分是噪声的线性泛函。 -/
theorem int_Li {f : E3 → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∀ᵐ ξ ∂(stdγ ℕ), ∫ x, f x * (G.I ξ : E3 → ℝ) x = G.Li (∫ x, f x • G.K.k x) ξ := by
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hfc
  have hk : Integrable (fun x => f x • G.K.k x) (volume : Measure E3) :=
    (hf.smul G.K.cont).integrable_of_hasCompactSupport hfc.smul_right
  refine LS.lin_ae _ G.M_mono.tendsto_atTop ?_
  filter_upwards [G.ae_Dom] with ξ hξ
  simp only [p_co]
  have hS := ENNReal.summable_toReal (hξ [])
  have h1 : ∀ j x, |fin (Finset.range (G.M j)) (fun n => ⟪G.b n, G.K.k x⟫) ξ| ≤ ∑' j, (Nl [] (G.ps (G.seg j) ξ)).toReal := fun j x => by
    have e : fin (Finset.range (G.M j)) (fun n => ⟪G.b n, G.K.k x⟫) ξ = ∑ i ∈ Finset.range (j + 1), (G.ps (G.seg i) ξ : E3 → ℝ) x := by
      have h2 : ∀ i, (G.ps (G.seg i) ξ : E3 → ℝ) x = fin (G.seg i) (fun n => ⟪G.b n, G.K.k x⟫) ξ := fun i => G.pw_ps (G.seg i) ξ [] x
      simp only [h2, fin]; exact (G.sum_seg _ j).symm
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun i => (Nl [] (G.ps (G.seg i) ξ)).toReal) fun i _ => ?_).trans (hS.sum_le_tsum _ fun _ _ => ENNReal.toReal_nonneg))
    have h3 := sup_Nl (G.ps_cpt (G.seg i) ξ) [] x
    rw [Real.enorm_eq_ofReal_abs] at h3
    exact (ENNReal.ofReal_le_iff_le_toReal (Nl_fin (G.ps_cpt _ _) [])).1 h3
  have h4 : Tendsto (fun j => ∫ x, f x * fin (Finset.range (G.M j)) (fun n => ⟪G.b n, G.K.k x⟫) ξ) atTop (𝓝 (∫ x, f x * (G.I ξ : E3 → ℝ) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x| * ∑' j, (Nl [] (G.ps (G.seg j) ξ)).toReal) (fun j => ?_) (hfi.abs.mul_const _)
      (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (G.I_lim hξ [] x).const_mul _)
    · refine (hf.mul ?_).aestronglyMeasurable
      unfold fin
      exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_const.inner G.K.cont)
    · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (h1 j x) (abs_nonneg _)
  refine h4.congr fun j => ?_
  simp only [fin, Finset.mul_sum]
  have hin : ∀ n, Integrable (fun x => ⟪G.b n, f x • G.K.k x⟫) (volume : Measure E3) := fun n => hk.const_inner _
  rw [integral_finsetSum _ fun n _ => ((hin n).const_mul (ξ n)).congr (ae_of_all _ fun x => by simp only [inner_smul_right]; ring)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← integral_inner hk, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [inner_smul_right]; ring)

lemma Li_exp (v : H) (t : ℝ) : Integrable (fun ξ => Real.exp (t * G.Li v ξ)) (stdγ ℕ) ∧ ∫ ξ, Real.exp (t * G.Li v ξ) ∂(stdγ ℕ) = Real.exp (t ^ 2 * ‖v‖ ^ 2 / 2) := by
  have := (G.co v).gau t
  rwa [G.co_norm] at this

lemma Li_sq (v : H) {lam : ℝ} (h0 : 0 ≤ lam) (h : lam * ‖v‖ ^ 2 ≤ 1 / 4) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (lam * G.Li v ξ ^ 2)) ∂(stdγ ℕ) ≤ 2 :=
  (G.co v).lin_sq h0 (by rwa [G.co_norm])

/-- **Cameron–Martin 公式。** -/
theorem Li_cm (v : H) {F : Xc → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F (ξ + (G.co v).c) ∂(stdγ ℕ) = ∫⁻ ξ, ENNReal.ofReal (Real.exp (G.Li v ξ - ‖v‖ ^ 2 / 2)) * F ξ ∂(stdγ ℕ) := by
  have := (G.co v).cm F hF
  rw [G.co_norm] at this
  rw [this]; exact lintegral_congr fun ξ => mul_comm _ _

end GF

end FC

end Flow

end ConformalPhi4
