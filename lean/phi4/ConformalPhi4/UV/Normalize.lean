import ConformalPhi4.UV.Amplitude
import ConformalPhi4.TheoremDCutLaw

/-! 归一化逐级传至定理 D 的联合弱极限。振幅 t 对应协方差 t²、
裸耦合 g/t⁴ 和裸质量 m/t²。 -/
open MeasureTheory Filter Topology ProbabilityTheory
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV
open DCutoff
noncomputable section
set_option maxHeartbeats 1300000
variable {D : DCutoff} {Δ t g m : ℝ} {L n k q : ℕ} {γ : Measure Sm} {ν : Law}

theorem bump_u (D : DCutoff) (ht : 0 < t) (x : R3) :
    (bump D t ht).u x = t^2 * D.u x := by
  rw [u,u,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [bump]
  ring

theorem bump_P (D : DCutoff) (ht : 0 < t) (Δ a b : ℝ) (x : R3) :
    (bump D t ht).P Δ a b x = t^2 * D.P Δ a b x := by
  rw [P,P,Cov141.PU,Cov141.PU,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun r _ => by rw [bump_u,mul_left_comm]

theorem eval_amp (t : ℝ) (φ : Sm) (x : R3) : eval (t • φ) x = t * eval φ x := rfl

theorem bump_V (D : DCutoff) (ht : 0 < t) (Δ g m a : ℝ) (φ : Sm) :
    (bump D t ht).V Δ (g/t^4) (m/t^2) a (t • φ) = D.V Δ g m a φ := by
  unfold V
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [bump_P,eval_amp,wick4,wick2]
  field_simp

theorem bump_gaussian (ht : 0 < t) (h : D.Gaussian Δ L n q γ) :
    (bump D t ht).Gaussian Δ L n q (γ.map (fun φ => t • φ)) := by
  have hp := h.1
  have hm : Measurable (fun φ : Sm => t • φ) := measurable_const_smul _
  have he (x : R3) : Measurable (fun φ : Sm => eval φ x) := ev_meas_at _
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable,⟨fun I => ⟨?_⟩⟩,fun x => ?_,
    fun x y => ?_,?_⟩
  · have hi : Measurable (fun φ : Sm => I.restrict (fun x => eval φ x)) :=
      measurable_pi_lambda _ fun x => he _
    rw [Measure.map_map hi hm]
    exact ((h.2.1.smul (fun _ => t)).hasGaussianLaw I).isGaussian_map
  · rw [integral_map hm.aemeasurable (he x).aestronglyMeasurable]
    simp only [eval_amp,integral_const_mul,h.2.2.1,mul_zero]
  · rw [integral_map (f := fun φ => eval φ x * eval φ y) hm.aemeasurable ((he x).mul (he y)).aestronglyMeasurable]
    have e (φ : Sm) : eval (t • φ) x * eval (t • φ) y = t^2 * (eval φ x * eval φ y) := by
      rw [eval_amp,eval_amp]; ring
    simp only [e,integral_const_mul,h.2.2.2.1,bump_P,tsum_mul_left]
  · refine (ae_map_iff hm.aemeasurable (measurable_periodicSet _)).mpr ?_
    filter_upwards [h.2.2.2.2] with φ hφ
    exact fun x z => congrArg (t * ·) (hφ x z)

lemma tilted_push {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {T : α → β} {u : β → ℝ} (ht : Measurable T) (hu : Measurable u) :
    (μ.map T).tilted u = (μ.tilted (u ∘ T)).map T := by
  ext s hs
  rw [Measure.map_apply ht hs,tilted_apply' _ _ hs,tilted_apply' _ _ (ht hs),
    integral_map ht.aemeasurable hu.exp.aestronglyMeasurable,
    setLIntegral_map hs (hu.exp.div_const _).ennreal_ofReal ht]
  rfl

theorem bump_cut (ht : 0 < t) (hl : 0 < L) (h : D.IsCut Δ g m L n k q ν) :
    (bump D t ht).IsCut Δ (g/t^4) (m/t^2) L n k q (amplify t ν) := by
  obtain ⟨γ,T,hγ,hT,hT',hi,hp,rfl⟩ := h
  let a := side L (n+k) q
  have ha : 0 < a := by unfold a side; positivity
  let r := (L:ℝ)^n
  let U := fun φ : Sm => -(bump D t ht).V Δ (g/t^4) (m/t^2) a φ
  let v := fun φ : Sm => -D.V Δ g m a φ
  let S := fun φ : Sm => t • φ
  have hv : U ∘ S = v := funext fun φ => congrArg Neg.neg (bump_V D ht Δ g m a φ)
  have hu : Measurable U := ((bump D t ht).measurable_V ..).neg
  have hs : Measurable S := measurable_const_smul _
  have hnew := bump_gaussian ht hγ
  have hr := measurable_rescaled ha r Δ
  refine ⟨γ.map S,rescaled ha r Δ,hnew,hr,
    hnew.2.2.2.2.mono fun _ hp => rescaled_apply ha _ _ hp,?_,
    Measure.isProbabilityMeasure_map (amplitude_meas t).aemeasurable,?_⟩
  · refine (integrable_map_measure hu.exp.aestronglyMeasurable hs.aemeasurable).mpr ?_
    change Integrable (fun φ => Real.exp ((U ∘ S) φ)) γ
    rw [hv]; exact hi
  · change ((γ.tilted v).map T).map (fun φ => t • φ) =
      ((γ.map S).tilted U).map (rescaled ha r Δ)
    rw [tilted_push γ hs hu,hv,Measure.map_map hr hs,Measure.map_map (amplitude_meas t) hT]
    refine Measure.map_congr ((tilted_absolutelyContinuous _ _).ae_le ?_)
    filter_upwards [hT',hγ.2.2.2.2] with φ he hp
    have hsφ : S φ ∈ periodicSet a := fun x z => congrArg (t * ·) (hp x z)
    refine ContinuousLinearMap.ext fun f => ?_
    change t * T φ f = rescaled ha r Δ (S φ) f
    rw [he,rescaled_apply ha r Δ hsφ,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [S,eval_amp,r]
    ring

theorem weak_amplify {ι : Type*} {l : Filter ι} {u : ι → Law}
    (h : WeakLim u l ν) (t : ℝ) : WeakLim (amplify t ∘ u) l (amplify t ν) := by
  intro G
  let T : C(Field R3, Field R3) := ⟨_,continuous_const_smul t⟩
  have e (μ : Law) : (∫ φ, G φ ∂amplify t μ) = ∫ φ, (G.compContinuous T) φ ∂μ :=
    integral_map (amplitude_meas t).aemeasurable G.continuous.aestronglyMeasurable
  simp only [Function.comp_apply,e]
  exact h (G.compContinuous T)

theorem bump_limit (ht : 0 < t) (hl : 0 < L) (h : D.IsLimit Δ g m L ν) :
    (bump D t ht).IsLimit Δ (g/t^4) (m/t^2) L (amplify t ν) := by
  obtain ⟨u,v,hu,hv,hν,h⟩ := h
  refine ⟨fun n k => amplify t ∘ u n k,fun n => amplify t ∘ v n,
    fun n k q => bump_cut ht hl (hu n k q),fun n k => ⟨?_,weak_amplify (hv n k).2 t⟩,
    Measure.isProbabilityMeasure_map (amplitude_meas t).aemeasurable,weak_amplify h t⟩
  have := (hv n k).1
  exact Measure.isProbabilityMeasure_map (amplitude_meas t).aemeasurable

end
end ConformalPhi4.Flow.FC.UV
