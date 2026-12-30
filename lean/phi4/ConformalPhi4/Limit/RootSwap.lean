import ConformalPhi4.Limit.BareRoot

/-! 末端根变量与裸空间变量的 Fubini 交换。对角和普通二点乘积共同处理。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume

variable {s l Λ : ℝ} (D : DCutoff) (Δ : ℝ) (hs : 0 < s) (ht : s ≤ 1)
  (he : l*s = Λ⁻¹) (α : ℝ) (b : R3)
  {E : Type} [MeasureSpace E] [SFinite (volume : Measure E)]
  {F : E → ℝ} {x y : E → E3}

def rootSpread (D : DCutoff) (Δ s : ℝ) (x y : E → E3) (F : E → ℝ) (z : E3) :=
  ∫ p, ((bareRoot D Δ s z : E3 → ℝ) (x p) * (bareRoot D Δ s z : E3 → ℝ) (y p)) * F p

omit [SFinite (volume : Measure E)] in
lemma kernel_pair_integrable {G : E → E3 → ℝ} {u : E → ℝ}
    (h : Measurable (Function.uncurry G)) (hi : ∀ p, Integrable (G p)) (hu : Integrable u)
    (hb : ∀ p, (∫ z, ‖G p z‖) ≤ u p) :
    Integrable (Function.uncurry G) (volume.prod volume) := by
  refine (integrable_prod_iff h.aestronglyMeasurable).mpr ⟨ae_of_all _ hi,?_⟩
  refine hu.mono' h.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hb p

set_option maxHeartbeats 600000 in
include hs ht he in
theorem root_swap (hx : Measurable x) (hy : Measurable y) (hm : Measurable F)
    (hi : Integrable (fun p => tubeWeight s (x p,y p) * F p)) :
    let H := rootIntegrand D l α b (rootSpread D Δ s x y F)
    Integrable H ∧ (∫ z, H z) = ∫ p, endKernel D Δ Λ s (coeff α b) (x p) (y p) * F p := by
  intro H
  let K := fun p z => rootKernel D Δ s l α b (x p) (y p) z
  let G := fun p z => K p z * F p
  have hxy : Measurable (fun p : E × E3 => ((x p.1,y p.1),p.2)) :=
    ((hx.prodMk hy).comp measurable_fst).prodMk measurable_snd
  have hk : Measurable (Function.uncurry K) := by
    have h := (rootKernel_cont D Δ s l α b).measurable.comp hxy
    simp only [Function.comp_def] at h
    exact h
  have hg : Measurable (Function.uncurry G) := hk.mul (hm.comp measurable_fst)
  have hint (p) : Integrable (G p) :=
    (rootKernel_int D Δ hs l α b (x p) (y p)).mul_const (F p)
  let B := polyCost α (l • b) * 4 * (s^(2*Δ) * D.supD [])
  have hbd (p) : (∫ z, ‖G p z‖) ≤ B * |tubeWeight s (x p,y p) * F p| := by
    simp only [G,norm_mul,integral_mul_const,Real.norm_eq_abs (F p)]
    rw [abs_mul,abs_of_nonneg (tubeWeight_nn _ _),← mul_assoc B]
    have h0 : (∫ z, ‖K p z‖) ≤ B * tubeWeight s (x p,y p) :=
      rootKernel_mass D Δ hs ht he α b (x p) (y p)
    exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
  have h := kernel_pair_integrable hg hint (hi.abs.const_mul B) hbd
  have hu : H = fun z => ∫ p, G p z := by
    funext z
    unfold H rootIntegrand rootSpread
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by
      dsimp only [G,K,rootKernel,rootFactor]; ring)
  rw [hu,← integral_integral_swap h]
  refine ⟨h.integral_prod_right,integral_congr_ae (ae_of_all _ fun p => ?_)⟩
  simp only [G,K,integral_mul_const,rootKernel_eq D Δ hs he]

lemma tube_diag (x : E3) (hs : 0 < s) : tubeWeight s (x,x) = 2 * growth2 x := by
  simp [tubeWeight,(inv_pos.mpr hs).le,two_mul]

include hs ht he in
theorem diag_swap {H : E3 → ℝ} (hm : Measurable H) (hi : Integrable (fun x => growth2 x * H x)) :
    let F := rootIntegrand D l α b (rootSpread D Δ s id id H)
    Integrable F ∧ (∫ z, F z) = (s^(2*Δ) * D.u 0) * ∫ x, coeff α (Λ⁻¹ • b) (euclid x) * H x := by
  have hi' : Integrable (fun x => tubeWeight s (x,x) * H x) := by
    simpa only [fun x => tube_diag x hs,mul_assoc] using hi.const_mul 2
  obtain ⟨h₁,h₂⟩ := root_swap D Δ hs ht he α b measurable_id measurable_id hm hi'
  refine ⟨h₁,h₂.trans ?_⟩
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [id_eq,endKernel,coeff_bare,sub_self,map_zero,smul_zero]; ring

lemma tube_meas (s : ℝ) : Measurable (tubeWeight s) :=
  Measurable.ite (measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const)
    ((growth_cont.measurable.comp measurable_fst).add (growth_cont.measurable.comp measurable_snd))
    measurable_const

def sourceField (j V : E3 → ℝ) (p : E3 × E3) := j p.1 * (1/2*j p.2 - V p.2)

lemma sourceField_meas {j V : E3 → ℝ} (hj : Continuous j) (hv : LocallyBoundedField V) :
    Measurable (sourceField j V) :=
  (hj.measurable.comp measurable_fst).mul (((hj.measurable.comp measurable_snd).const_mul _).sub
    (hv.1.comp measurable_snd))

lemma source_tube (s : ℝ) {j V : E3 → ℝ} (hj : Continuous j)
    (hc : HasCompactSupport j) (hv : LocallyBoundedField V) :
    Integrable (fun p => tubeWeight s p * sourceField j V p) := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0:E3)
  let K := tsupport j ×ˢ Metric.closedBall (0:E3) (R+s⁻¹)
  have hK : IsCompact K := hc.isCompact.prod (isCompact_closedBall ..)
  have h₁ : Continuous (fun p : E3 × E3 => (growth2 p.1+growth2 p.2)*j p.1) :=
    ((growth_cont.comp continuous_fst).add (growth_cont.comp continuous_snd)).mul
      (hj.comp continuous_fst)
  let u := fun x y => tubeWeight s (x,y)
  have h₂ : Integrable (fun p : E3 × E3 => u p.1 p.2 * j p.1) := by
    have hi := (h₁.norm.continuousOn.integrableOn_compact (μ := volume) hK).integrable_indicator
      hK.measurableSet
    refine hi.mono' ((tube_meas s).mul (hj.measurable.comp measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    by_cases ha : j p.1 = 0
    · simp only [ha,mul_zero,norm_zero]; exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    by_cases ht : ‖p.1-p.2‖ ≤ s⁻¹
    · have hx := subset_tsupport _ ha
      have h := Metric.mem_closedBall.mp (hR hx)
      rw [dist_zero_right] at h
      have h' : p ∈ K := ⟨hx,Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]; rw [norm_sub_rev] at ht; linarith [norm_sub_norm_le p.2 p.1])⟩
      rw [Set.indicator_of_mem h']; simp only [u,tubeWeight,if_pos ht,le_refl]
    simp only [u,tubeWeight,if_neg ht,zero_mul,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  simp only [sourceField,← mul_assoc (tubeWeight s _)]
  exact source_integrable (K := u) (Ward1.BC.ofCont hj hc) hv h₂

end
end ConformalPhi4.Limit
