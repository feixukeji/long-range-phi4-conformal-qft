import ConformalPhi4.UV.Infrared
import ConformalPhi4.UV.Normalize

/-! 平移有限截断观测，相当于把红外轮廓反向平移。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV
open Smear CutMeas CD
noncomputable section
set_option maxHeartbeats 1200000

def move (z : R3) (φ : Field R3) : Field R3 :=
  (φ : 𝓢(R3,ℝ) →L[ℝ] ℝ).comp (SchwartzMap.compSubConstCLM ℝ z)

lemma move_meas (z : R3) : Measurable (move z) :=
  (WeakDual.continuous_of_continuous_eval (g := move z)
    fun f => FieldBorel.cont_ev (tr z f)).measurable

lemma move_eval (z : R3) (φ : Field R3) (f : 𝓢(R3,ℝ)) : move z φ f = φ (tr z f) := rfl

lemma move_cancel (z : R3) (φ : Field R3) : move (-z) (move z φ) = φ := by
  apply ContinuousLinearMap.ext
  intro f
  change φ (tr z (tr (-z) f)) = φ f
  rw [tr_tr,neg_add_cancel,show tr (0:R3) f = f by ext; simp [tr_apply]]

variable {μ : Law} {Δ g m a ℓ b : ℝ} {ha : 0 < a} {ρ : Mollifier R3} {χ : IRCutoff R3}

theorem gaussian_move (hμ : IsFractionalGaussian Δ μ) (z : R3) :
    μ.map (move z) = μ := by
  have := hμ.1
  have ht := Measure.isProbabilityMeasure_map (μ := μ) (move_meas z).aemeasurable
  apply FieldBorel.ext_charFun
  intro f
  rw [integral_map (move_meas _).aemeasurable (WeakConv.cexp_cont f).aestronglyMeasurable]
  simp_rw [move_eval,mul_comm _ Complex.I]
  rw [hμ.2,hμ.2,covForm_tr]

theorem move_smear (ρ : Mollifier R3) (ha : 0 < a) (φ : Field R3) (z x : R3) :
    ρ.smear ha (move z φ) x = ρ.smear ha φ (x+z) := by
  rw [smear_eq,smear_eq,fv,fv,move_eval,tr_tr]

theorem move_Tm (ρ : Mollifier R3) (ha : 0 < a) (φ : Field R3) (z : R3) (f : 𝓢(R3,ℝ)) :
    Tm ρ ha (move z φ) f = Tm ρ ha φ (tr z f) := by
  rw [Tm_apply,Tm_apply]
  conv_rhs => rw [← integral_add_right_eq_self _ z]
  simp only [move_smear,tr_apply,add_sub_cancel_right]

theorem move_tilt (hμ : IsFractionalGaussian Δ μ) (z : R3) {A : Field R3 → ℝ}
    (hm : Measurable A) :
    (μ.tilted A).map (move z) = μ.tilted (A ∘ move (-z)) := by
  have hh := tilted_push μ (move_meas z) (hm.comp (move_meas (-z)))
  rw [gaussian_move hμ,
    show (A ∘ move (-z)) ∘ move z = A by ext φ; simp [move_cancel]] at hh
  exact hh.symm

lemma shifted_profile {δ DD Mx : ℝ} (h : Prof χ.toFun δ DD Mx) {v : R3}
    (hv : ‖v‖ ≤ δ/2) :
    Prof (fun x => χ.toFun (x+v)) (δ/2) (DD + δ/2) Mx := by
  have hd := h.δ0
  have hD := h.D0
  refine ⟨h.cont.comp (continuous_id.add continuous_const),fun _ => h.nn _,fun _ => h.bd _,
    fun x hx => h.one _ ?_,fun x hx => h.zero _ ?_,by positivity,by positivity⟩
  · linarith [norm_add_le x v]
  · have hu := norm_sub_le (x+v) v
    rw [add_sub_cancel_right] at hu
    linarith

variable {s : SD} {v : VB s}

lemma shifted_action (hℓ : 0 < ℓ) (hb : 0 < b) (B : Bare v ρ ℓ ha g m)
    (χ : IRCutoff R3) (φ : Field R3) (z : R3) :
    action s.D.Δ ρ χ ha b g m (move (-z) φ) =
      ∫ y : E3, thb (fun x => χ.toFun (x + b⁻¹ • z)) (b/(a*ℓ)) y *
        qf (v.gk 0) (v.μk 0) (v.ck 0) (Xm ha s.D ρ ℓ φ y) := by
  let u := (a*ℓ)⁻¹ • WithLp.ofLp z
  have ht := mul_pos ha hℓ
  have hu : (a*ℓ) • (WithLp.toLp 2 u : R3) = z := smul_inv_smul₀ ht.ne' z
  have he (x : R3) : (b/(a*ℓ))⁻¹ • x = b⁻¹ • (a*ℓ) • x := by
    rw [smul_smul,inv_div,inv_mul_eq_div]
  rw [B.act ha hℓ χ hb]
  conv_lhs => rw [← integral_add_right_eq_self _ u]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e : (WithLp.toLp 2 (y+u) : R3) =
      WithLp.toLp 2 y + (WithLp.toLp 2 u : R3) := rfl
  simp only [Xm,thb,e,move_smear,he,smul_add,hu,add_neg_cancel_right]

/-- 等式右侧的测试函数固定，所有平移都进入裸势的轮廓中。 -/
theorem shifted_cut_char (hρ : RhoOf s.D ρ ℓ) (hℓ : 0 < ℓ)
    (hr : Rad (s.D.g : E3 → ℝ)) (hn : s.D.Nrm) (B : Bare v ρ ℓ ha g m)
    {δ DD Mx : ℝ} {z : R3}
    (H : Prof (fun x => χ.toFun (x + b⁻¹ • z)) δ DD Mx)
    (hb : 0 < b) (hμ : IsFractionalGaussian s.D.Δ μ) {G : Gm s} {w : V0d v G}
    (hR : (G.M : ℝ) + 1 ≤ G.Rg) (hDD : b/(a*ℓ)*DD ≤ G.M)
    (hV : ∀ x, w.V0 x = Vw v.P s.odd (thb (fun x => χ.toFun (x+b⁻¹ • z)) (b/(a*ℓ)))
      (v.gk 0) (v.μk 0) (v.ck 0) x)
    {f : 𝓢(R3,ℝ)} {R : ℕ} (T : Tst (fU s.D.Δ (a*ℓ) f) R) (hRM : (R:ℝ) ≤ G.M) :
    char ((μ.tilted fun φ => -action s.D.Δ ρ χ ha b g m φ).map (Tm ρ ha)) (tr z f) =
      ∫ φ, Complex.exp (Complex.I * (ell (fU s.D.Δ (a*ℓ) f) φ : ℂ)) ∂(Md.gib w.vb) := by
  let A := action s.D.Δ ρ χ ha b g m
  let θ := thb (fun x => χ.toFun (x+b⁻¹ • z)) (b/(a*ℓ))
  have hm : Measurable A := action_meas ..
  have hm' := hm.comp (move_meas (-z))
  have hμp := hμ.1
  have hi : Integrable (fun φ => Real.exp (-(A (move (-z) φ)))) μ := by
    have h : Integrable (fun φ => Real.exp (-A φ)) (μ.map (move (-z))) := by
      rw [gaussian_move hμ]
      exact CutMeas.exp_int ρ ha χ hb _ (B.gpos ha hℓ) m
    exact h.comp_measurable (move_meas _)
  have hs : ∀ y, (G.M:ℝ) < ‖y‖ → θ y = 0 := fun y hy =>
    H.thb_zero (div_pos hb (mul_pos ha hℓ)) (hDD.trans_lt hy)
  have hF : Continuous (Function.uncurry fun (y : E3) (t : ℝ) => t * fU s.D.Δ (a*ℓ) f y) :=
    continuous_snd.mul ((fU_cont _ _ _).comp continuous_fst)
  have law := link_law (m := G.md) (v := w.vb) (θ := θ) ha rfl hρ hℓ hr hn hμ
    (by change (G.M:ℝ) < G.Rg; linarith) (H.thb_cont _) hs hV hm' hi
    (fun φ => shifted_action hℓ hb B χ φ z) hF (isCompact_closedBall (0:E3) R)
    (fun y hy t => by rw [mem_closedBall_zero_iff,not_le] at hy; rw [T.supp y hy,mul_zero])
    (fun y hy => by rw [mem_closedBall_zero_iff] at hy; change ‖y‖ < G.Rg; linarith)
  let Q := μ.tilted fun φ => -A φ
  have he : Q.map (move z) = μ.tilted fun φ => -(A (move (-z) φ)) := move_tilt hμ z hm.neg
  have hmap : (Q.map (Tm ρ ha)).map (fun φ : Field R3 => φ (tr z f)) =
      (Md.gib w.vb).map (ell (fU s.D.Δ (a*ℓ) f)) := by
    rw [Measure.map_map (FieldBorel.cont_ev _).measurable (Tm_meas ρ ha)]
    simp only [Function.comp_apply] at law
    rw [← he,Measure.map_map (obs_meas1 (D := G.md.s.D) (ρ := ρ) (ℓ := ℓ) ha hF) (move_meas z)] at law
    refine Eq.trans ?_ law
    exact congrArg (fun U => Q.map U) (funext fun φ =>
      (move_Tm ρ ha φ z f).symm.trans (Tm_unit ha s.D hℓ _ _))
  have hE : Measurable (fun x : ℝ => Complex.exp ((x:ℂ) * Complex.I)) := by fun_prop
  unfold char
  rw [← integral_map (FieldBorel.cont_ev (tr z f)).measurable.aemeasurable
    hE.aestronglyMeasurable,hmap,integral_map T.meas.aemeasurable hE.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun φ => congrArg Complex.exp (mul_comm _ _))

end
end ConformalPhi4.Flow.FC.UV
