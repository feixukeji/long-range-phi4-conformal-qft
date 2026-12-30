import ConformalPhi4.BMS.TaylorAverage

/-! B9 的弱积分。只假设每个场值可测。先在固定方向上取积分，
再用逐点选取的近极值方向把支配收敛提升到算子范数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 800000
namespace Fluct

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {F : Ω → E → ℂ} {n j : ℕ}

private lemma almost_norm (D : E [×j]→L[ℝ] ℂ) :
    ∃ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) ∧ ‖D‖ ≤ 2 * ‖D v‖ := by
  by_cases hz : D = 0
  · exact ⟨fun _ => 0,by simp,by simp [hz]⟩
  by_contra! h
  have ht : sharp (normSeminorm ℝ E) D ≤ ENNReal.ofReal (‖D‖/2) := by
    refine iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
    linarith [h (fun i => (v i).val) (fun i => (v i).property)]
  have he := opNorm_of_sharp zero_lt_one (fun v => le_of_eq (one_mul ‖v‖).symm)
    (by positivity) ht
  rw [one_pow,one_mul] at he
  linarith [norm_pos_iff.mpr hz]

private lemma weak_limit {x : E} (A : E → E [×j]→L[ℝ] ℂ)
    (D : E → Ω → E [×j]→L[ℝ] ℂ) (w : E → ℝ) (hw : ∀ y, 0 ≤ w y)
    (hi : ∀ y v, Integrable (fun ω => D y ω v) μ)
    (he : ∀ y v, A y v = ∫ ω, D y ω v ∂μ)
    {b : Ω → ℝ} (hb : Integrable b μ)
    (hd : ∀ᶠ y in 𝓝 x, ∀ ω, w y * ‖D y ω‖ ≤ b ω)
    (ht : ∀ ω, Tendsto (fun y => w y * ‖D y ω‖) (𝓝 x) (𝓝 0)) :
    Tendsto (fun y => w y * ‖A y‖) (𝓝 x) (𝓝 0) := by
  choose v hv hv' using fun y => almost_norm (A y)
  have hvD (y ω) : w y * ‖D y ω (v y)‖ ≤ w y * ‖D y ω‖ :=
    mul_le_mul_of_nonneg_left (((D y ω).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
        (fun i _ => hv y i)))) (hw y)
  let G := fun y ω => w y • D y ω (v y)
  have hG : Tendsto (fun y => ∫ ω, G y ω ∂μ) (𝓝 x) (𝓝 0) := by
    rw [← integral_zero Ω ℂ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence b
      (Eventually.of_forall fun y => (hi y (v y)).aestronglyMeasurable.const_smul (w y))
      (hd.mono fun y hy => ae_of_all _ fun ω => ?_) hb (ae_of_all _ fun ω => ?_)
    · rw [norm_smul,Real.norm_of_nonneg (hw _)]
      exact (hvD ..).trans (hy _)
    · apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [G,norm_smul,Real.norm_of_nonneg (hw _)]
      exact squeeze_zero (fun y => mul_nonneg (hw _) (norm_nonneg _)) (fun y => hvD y ω) (ht ω)
  refine squeeze_zero (fun y => mul_nonneg (hw _) (norm_nonneg _)) (fun y => ?_)
    (show Tendsto (fun y => 2 * ‖∫ ω, G y ω ∂μ‖) _ (𝓝 0) by
      simpa only [norm_zero,mul_zero] using hG.norm.const_mul (2:ℝ))
  unfold G
  rw [integral_smul,← he,norm_smul,Real.norm_of_nonneg (hw _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hv' y) (hw _)

structure WeakJets (μ : Measure Ω) (n : ℕ) (F : Ω → E → ℂ) : Prop where
  smooth : ∀ ω, ContDiff ℝ n (F ω)
  meas : ∀ x, AEStronglyMeasurable (fun ω => F ω x) μ
  bound : ∀ j ≤ n, ∀ x, ∃ s ∈ 𝓝 x, ∃ b : Ω → ℝ, Integrable b μ ∧
    ∀ ω, ∀ y ∈ s, ‖iteratedFDeriv ℝ j (F ω) y‖ ≤ b ω

namespace WeakJets
variable (H : WeakJets μ n F)
include H

private lemma meas_eval (hj : j ≤ n) (x : E) (v : Fin j → E) :
    AEStronglyMeasurable (fun ω => iteratedFDeriv ℝ j (F ω) x v) μ := by
  induction j generalizing x with
  | zero => simpa only [iteratedFDeriv_zero_apply] using H.meas x
  | succ j ih =>
    let G (ω : Ω) := iteratedFDeriv ℝ j (F ω)
    let T := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℂ (Fin.tail v)
    let r := fun k : ℕ => 1 / ((k:ℝ)+1)
    have ht : Tendsto r atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k => (show (0:ℝ) < r k by unfold r; positivity).ne'⟩
    have hd (ω : Ω) : HasDerivAt (fun t : ℝ => T (G ω (x + t • v 0)))
        (iteratedFDeriv ℝ (j+1) (F ω) x v) 0 := by
      have h₁ : HasDerivAt (fun t : ℝ => x + t • v 0) (v 0) 0 := by
        simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (v 0)).const_add x)
      have h₂ := (contDiff_nat_iff_continuous_differentiable.mp (H.smooth ω)).2 j hj
      have h₃ := T.hasFDerivAt.comp_hasDerivAt 0
        ((h₂ _).hasFDerivAt.comp_hasDerivAt 0 h₁)
      rw [iteratedFDeriv_succ_apply_left]
      simpa only [zero_smul,add_zero,Function.comp_def,G] using! h₃
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k ω => (r k)⁻¹ • (T (G ω (x + (0+r k) • v 0)) - T (G ω (x+ (0:ℝ) • v 0))))
      (fun k => ?_) (ae_of_all _ fun ω => (hd ω).tendsto_slope_zero.comp ht)
    exact ((ih (by omega) (x+(0+r k) • v 0) (Fin.tail v)).sub
      (ih (by omega) (x+(0:ℝ) • v 0) (Fin.tail v))).const_smul (r k)⁻¹

lemma int_eval (hj : j ≤ n) (x : E) (v : Fin j → E) :
    Integrable (fun ω => iteratedFDeriv ℝ j (F ω) x v) μ := by
  obtain ⟨s,hs,b,hb,h⟩ := H.bound j hj x
  exact (hb.mul_const (∏ i, ‖v i‖)).mono' (H.meas_eval hj x v) (ae_of_all _ fun ω =>
    (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (h ω x (mem_of_mem_nhds hs)) (by positivity)))

private def jet (hj : j ≤ n) (x : E) : E [×j]→L[ℝ] ℂ := by
  let A : MultilinearMap ℝ (fun _ : Fin j => E) ℂ :=
    { toFun v := ∫ ω, iteratedFDeriv ℝ j (F ω) x v ∂μ
      map_update_add' v i z w := by
        simp only [ContinuousMultilinearMap.map_update_add]
        exact integral_add (H.int_eval hj x _) (H.int_eval hj x _)
      map_update_smul' v i c z := by
        simp only [ContinuousMultilinearMap.map_update_smul,integral_smul] }
  have hb := (H.bound j hj x).choose_spec.2
  refine A.mkContinuous (∫ ω, hb.choose ω ∂μ) fun v => ?_
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hb.choose_spec.1.mul_const _)
    (ae_of_all _ fun ω => (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hb.choose_spec.2 ω x
        (mem_of_mem_nhds (H.bound j hj x).choose_spec.1)) (by positivity)))

private lemma jet_eval (hj : j ≤ n) (x : E) (v : Fin j → E) :
    H.jet hj x v = ∫ ω, iteratedFDeriv ℝ j (F ω) x v ∂μ := rfl

private lemma continuous (hj : j ≤ n) : Continuous (H.jet hj) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨s,hs,b,hb,h⟩ := H.bound j hj x
  let G := fun y ω => iteratedFDeriv ℝ j (F ω) y - iteratedFDeriv ℝ j (F ω) x
  have ht := weak_limit (x := x) (fun y => H.jet hj y - H.jet hj x) G
    (fun _ => 1) (fun _ => zero_le_one)
    (fun y v => (H.int_eval hj y v).sub (H.int_eval hj x v))
    (fun y v => (integral_sub (H.int_eval hj y v) (H.int_eval hj x v)).symm)
    (hb.add hb) (eventually_of_mem hs fun y hy ω => by
      rw [one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (h ω _ hy) (h ω _ (mem_of_mem_nhds hs))))
    (fun ω => by
      have hc := (contDiff_nat_iff_continuous_differentiable.mp (H.smooth ω)).1 j hj
      simpa only [G,one_mul,sub_self,norm_zero] using ((hc.tendsto x).sub_const
        (iteratedFDeriv ℝ j (F ω) x)).norm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [one_mul] using ht

private lemma derivative (hj : j < n) (x : E) :
    HasFDerivAt (H.jet hj.le) ((H.jet hj x).curryLeft) x := by
  obtain ⟨s,hs,b,hb,h⟩ := H.bound (j+1) hj x
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let G (ω : Ω) := iteratedFDeriv ℝ j (F ω)
  let D (y : E) (ω : Ω) := G ω y - G ω x - fderiv ℝ (G ω) x (y-x)
  have hi (y : E) (v : Fin j → E) :
      Integrable (fun ω => fderiv ℝ (G ω) x (y-x) v) μ := by
    simpa only [iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons] using
      H.int_eval hj x (Fin.cons (y-x) v)
  have hdiff (ω) : Differentiable ℝ (G ω) :=
    (contDiff_nat_iff_continuous_differentiable.mp (H.smooth ω)).2 j hj
  have hd (ω) (y) (hy : y ∈ Metric.ball x r) : ‖fderiv ℝ (G ω) y‖ ≤ b ω := by
    rw [show G ω = iteratedFDeriv ℝ j (F ω) from rfl,norm_fderiv_iteratedFDeriv]
    exact h ω y (hsub hy)
  rw [hasFDerivAt_iff_tendsto]
  refine weak_limit (fun y => H.jet hj.le y - H.jet hj.le x - (H.jet hj x).curryLeft (y-x))
    D _ (fun _ => by positivity) (fun y v =>
      ((H.int_eval hj.le y v).sub (H.int_eval hj.le x v)).sub (hi y v)) ?_ (hb.add hb) ?_
    (fun ω => hasFDerivAt_iff_tendsto.mp (hdiff ω x).hasFDerivAt)
  · intro y v
    simp only [D,sub_apply,ContinuousMultilinearMap.curryLeft_apply,jet_eval]
    have hsub' : Integrable (fun ω => G ω y v - G ω x v) μ :=
      (H.int_eval hj.le y v).sub (H.int_eval hj.le x v)
    rw [integral_sub hsub' (hi y v),← integral_sub (H.int_eval hj.le y v) (H.int_eval hj.le x v)]
    simp only [G,iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons]
  · filter_upwards [Metric.ball_mem_nhds x hr] with y hy ω
    have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
    have h₁ := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff ω z) (hd ω) hx hy
    have h₂ := ((fderiv ℝ (G ω) x).le_opNorm (y-x)).trans
      (mul_le_mul_of_nonneg_right (hd ω x hx) (norm_nonneg _))
    have h₃ : 0 ≤ b ω := (norm_nonneg (fderiv ℝ (G ω) x)).trans (hd ω x hx)
    by_cases hz : y = x
    · subst y
      rw [sub_self,norm_zero,inv_zero,zero_mul]
      exact add_nonneg h₃ h₃
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))]
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by rw [Pi.add_apply]; ring))

private lemma identity (hj : j ≤ n) :
    iteratedFDeriv ℝ j (fun y => ∫ ω, F ω y ∂μ) = H.jet hj := by
  induction j with
  | zero => ext1 x; ext1 v; simp only [iteratedFDeriv_zero_apply,jet_eval]
  | succ j ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left,ih (by omega),Function.comp_apply,
      (H.derivative hj x).fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) ℂ).symm_apply_apply _

theorem interchange (hj : j ≤ n) (x : E) (v : Fin j → E) :
    iteratedFDeriv ℝ j (fun y => ∫ ω, F ω y ∂μ) x v =
    ∫ ω, iteratedFDeriv ℝ j (F ω) x v ∂μ := by rw [H.identity hj,jet_eval]

theorem contDiff : ContDiff ℝ n (fun y => ∫ ω, F ω y ∂μ) := by
  rw [contDiff_nat_iff_continuous_differentiable]
  constructor
  · intro j hj
    rw [H.identity hj]
    exact H.continuous hj
  · intro j hj
    rw [H.identity hj.le]
    exact fun x => (H.derivative hj x).differentiableAt

end WeakJets

open private Order.sharp_from_jet from ConformalPhi4.BMS.TaylorAverage

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {h : ℝ}
local notation "V" => Field σ hσ X

theorem weak_of_jet {G : Ω → Field σ hσ X → ℂ} (T : TraceBound σ hσ X)
    (hh : 0 < h) (hs : ∀ ω, ContDiff ℝ n (G ω))
    (hm : ∀ x, AEStronglyMeasurable (fun ω => G ω x) μ)
    (hd : ∀ x, ∃ s ∈ 𝓝 x, ∃ b : Ω → ℝ, Integrable b μ ∧ (∀ ω, 0 ≤ b ω) ∧
       ∀ ω, ∀ y ∈ s, fieldJet n h (G ω) y ≤ ENNReal.ofReal (b ω)) :
    WeakJets μ n G := by
  obtain ⟨C,hC,hp⟩ := T
  refine ⟨hs,hm,fun j hj x => ?_⟩
  obtain ⟨s,hs,b,hb,hb₀,he⟩ := hd x
  refine ⟨s,hs,_,(hb.const_mul (h^j/(j.factorial:ℝ))⁻¹).const_mul ((C+1)^j),fun ω y hy => ?_⟩
  exact opNorm_of_sharp (by positivity : 0 < C+1)
    (fun u => (hp u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (mul_nonneg (by positivity) (hb₀ ω)) (Order.sharp_from_jet hh hj (he ω y hy))

theorem average_bound {G : Ω → Field σ hσ X → ℂ} (J : WeakJets μ n G)
    (hh : 0 < h) (φ : V) {a : ℝ≥0∞} (ha : a ≠ ⊤)
    {b : Ω → ℝ} (hb : Integrable b μ) (hb₀ : ∀ ω, 0 ≤ b ω)
    (hj : ∀ ω, fieldJet n h (G ω) φ ≤ a * ENNReal.ofReal (b ω)) :
    fieldJet n h (fun y => ∫ ω, G ω y ∂μ) φ ≤
      (n+1:ℝ≥0∞) * (a * ENNReal.ofReal (∫ ω, b ω ∂μ)) := by
  refine le_trans (b := ∑ _j ∈ range (n+1), a * ENNReal.ofReal (∫ ω, b ω ∂μ)) ?_
    (by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one])
  refine sum_le_sum fun j hj' => ?_
  have hj₁ := Nat.le_of_lt_succ (mem_range.mp hj')
  have hw : 0 < h^j / (j.factorial:ℝ) := by positivity
  unfold sharp
  rw [ENNReal.mul_iSup,← ENNReal.ofReal_toReal ha,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← integral_const_mul]
  refine iSup_le fun v => ?_
  rw [J.interchange hj₁,← ENNReal.ofReal_mul hw.le,← Real.norm_of_nonneg hw.le,
    ← norm_smul,← integral_smul]
  refine ENNReal.ofReal_le_ofReal (norm_integral_le_of_norm_le (hb.const_mul _) (ae_of_all _ fun ω => ?_))
  rw [norm_smul,Real.norm_of_nonneg hw.le]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (hb₀ ω))).mp
  rw [ENNReal.ofReal_mul hw.le,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ha]
  exact (mul_le_mul_of_nonneg_left (sharp_eval_le _ _ (fun i => (v i).property)) zero_le).trans
    ((single_le_sum (f := fun k => ENNReal.ofReal (h^k / k.factorial) *
      sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ k (G ω) φ)) (fun _ _ => zero_le) hj').trans (hj ω))

end Fluct
end
end ConformalPhi4.BMS.Order
