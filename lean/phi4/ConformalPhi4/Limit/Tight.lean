import ConformalPhi4.Limit.Weak
import ConformalPhi4.Limit.Energy
import ConformalPhi4.Tight

/-! 第一重 WeakLim。能量法的常数允许依赖紫外尺度，适用于所有周期。
得到的 WeakLim 对 𝒮′ 上全部有界连续函数成立。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff WeakConv Volume

variable {D : DCutoff} {Δ g μ : ℝ} {L n m : ℕ}

theorem cut_tight (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    {u : ℕ → Law} (hu : ∀ q, D.IsCut Δ g μ L n m q (u q)) :
    IsTightMeasureSet (Set.range u) := by
  obtain ⟨B,hB,h⟩ := tilted_point D hL hd (n+m) hg μ
  let Λ := (L:ℝ)^n
  have hΛ : 0 < Λ := pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) _
  let C := Λ^Δ * B
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hΛ.le _) hB
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro δ hδ
  have ht : Tendsto (fun N : ℕ => ENNReal.ofReal (C * 2^7 * Iw R3 (7-0) / N))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  obtain ⟨N,hN,hN'⟩ := ((ht.eventually_le_const hδ).and (eventually_gt_atTop 0)).exists
  refine ⟨_,KK_compact (E := R3) 7 N,?_⟩
  rintro _ ⟨q,rfl⟩
  obtain ⟨γ,law⟩ := D.exists_gaussian Δ hL (n+m) q
  have := law.1
  let a := side L (n+m) q
  have ha := side_positive hL (n+m) q
  let Q := γ.tilted fun φ => -D.V Δ g μ a φ
  have hi := D.integrable_density (γ := γ) hg Δ μ a
  have : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hi
  let Φ := rescaled ha Λ Δ
  have hm : Measurable Φ := measurable_rescaled ha Λ Δ
  have he : u q = Q.map Φ := (hu q).unique ⟨γ,Φ,law,hm,
    law.2.2.2.2.mono (fun _ hp => rescaled_apply ha _ _ hp),hi,
      Measure.isProbabilityMeasure_map hm.aemeasurable,rfl⟩
  let Ψ := fun (φ : Sm) (y : R3) => Λ^Δ * eval φ (Λ • y)
  have hΨ : Measurable (Function.uncurry Ψ) := (eval_joint.comp
    (measurable_fst.prodMk ((continuous_const_smul Λ).measurable.comp measurable_snd))).const_mul _
  rw [he]
  refine (tight_of_rep (Q := Q) hm hΨ (DD := fun f y => f y) (m := 7) (p := 0)
    (q := 7) (c := 2^7) (by positivity) hC (by simp; norm_num) ?_ ?_ ?_ hN').trans hN
  · intro φ f
    by_cases hp : φ ∈ periodicSet a
    · rw [show Φ φ f = _ from rescaled_apply ha Λ Δ hp f]
      exact abs_integral_le_integral_abs.trans_eq
        (integral_congr_ae (Eventually.of_forall fun _ => abs_mul _ _))
    · have hz : Φ φ = 0 := dif_neg hp
      rw [hz,show (0 : Field R3) f = 0 from rfl,abs_zero]
      exact integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  · intro f y
    exact_mod_cast P_decay 7 f y
  · intro y
    obtain ⟨hi,hb⟩ := h q γ law (WithLp.ofLp (Λ • y))
    have hp := Real.rpow_pos_of_pos hΛ Δ
    have h₁ : Integrable (fun φ => |Ψ φ y|) Q := by
      simp only [Ψ,abs_mul,abs_of_pos hp]
      exact hi.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal h₁ (Eventually.of_forall fun _ => abs_nonneg _)]
    simp only [Ψ,abs_mul,abs_of_pos hp,integral_const_mul,Real.rpow_zero,mul_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb hp.le)

variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {ε : ℝ}
  {A : D.Dynamics P ε}

theorem volume_limit (h : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    {u : ℕ → Law} (hu : ∀ q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u q)) :
    ∃ v : Law, IsProbabilityMeasure v ∧ WeakLim u atTop v ∧ Abstract.HasExp v ∧
      (∀ f : Test, HasCompactSupport f → Abstract.lap v f = volTransform u f) ∧
      ∀ f k : Test, HasCompactSupport f → HasCompactSupport k →
        Tendsto (fun q => response (u q) f k) atTop (𝓝 (response v f k)) := by
  obtain ⟨v,hp,hw,he,hv⟩ := cut_weak h hc hg hu (cut_tight P.odd.pos (dim_lower A) hg hu)
  have : ∀ q, IsProbabilityMeasure (u q) := by
    intro q
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := hu q
    exact hp
  exact ⟨v,hp,hw,he,hv,fun _ _ hf hk => ((cut_moments h hc hg hu).mixed hw hf hk).2.2⟩

theorem Input.first_limit (h : Input D P) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ),
      A.Critical g μ → 0 < g →
      ∃ (cut : ℕ → ℕ → ℕ → Law) (vol : ℕ → ℕ → Law),
        (∀ n m q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (cut n m q)) ∧
        (∀ n m, IsProbabilityMeasure (vol n m) ∧ WeakLim (cut n m) atTop (vol n m) ∧
          Abstract.HasExp (vol n m) ∧ ∀ f : Test, HasCompactSupport f → ∀ r,
            Encloses (blocks r) f → Abstract.lap (vol n m) f = laplace A g μ n m r f) := by
  filter_upwards [h.single] with ε hs
  intro A g μ hc hg
  choose u hu using fun (n m q : ℕ) =>
    D.exists_cut (BMS.scalingDimension ε) P.odd.pos hg μ n m q
  choose v hp hw he hz _ using fun n m => volume_limit hs hc hg (hu n m)
  refine ⟨u,v,hu,fun n m => ⟨hp n m,hw n m,he n m,fun f hf r hr => ?_⟩⟩
  exact (hz n m f hf).trans (fixed_laplace hs hc hg n m hf hr (hu n m)).limUnder_eq

end
end ConformalPhi4.Limit
