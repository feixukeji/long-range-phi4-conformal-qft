import ConformalPhi4.Limit.Polynomial

/-! 在固定的可积空间核上逐项取体积极限。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (DD KK)
variable {γ : ℕ → Measure Sm} {W : ℕ → Sm → ℝ} {F : ℝ → ℝ → ℝ}
  {E : Type*} [MeasurableSpace E] {μ : Measure E} {K : E → ℝ} {x y : E → E3}

lemma sample_meas [∀ q, IsProbabilityMeasure (γ q)] (hw : ∀ q, Measurable (W q))
    (hF : Continuous (Function.uncurry F)) (hx : Measurable x) (hy : Measurable y) (q : ℕ) :
    Measurable (fun z => sample γ W (atPair F (x z) (y z)) q) := by
  have hh : Measurable fun p : E × Sm => W q p.2 * atPair F (x p.1) (y p.1) p.2 :=
    ((hw q).comp measurable_snd).mul (hF.measurable.comp
      ((joint_meas.comp (measurable_snd.prodMk (hx.comp measurable_fst))).prodMk
      (joint_meas.comp (measurable_snd.prodMk (hy.comp measurable_fst)))))
  exact hh.stronglyMeasurable.integral_prod_right' (ν := γ q) |>.measurable.div_const _

lemma PairLimit.meas [∀ q, IsProbabilityMeasure (γ q)] (h : PairLimit γ W F)
    (hw : ∀ q, Measurable (W q)) (hF : Continuous (Function.uncurry F))
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun z => localLimit γ W (atPair F (x z) (y z))) :=
  measurable_of_tendsto_metrizable (sample_meas hw hF hx hy)
    (tendsto_pi_nhds.mpr fun _ => h.tendsto _ _)

theorem PairLimit.spread [∀ q, IsProbabilityMeasure (γ q)] (h : PairLimit γ W F)
    (hw : ∀ q, Measurable (W q)) (hF : Continuous (Function.uncurry F))
    (hx : Measurable x) (hy : Measurable y) (hi : Integrable K μ) :
    Tendsto (fun q => ∫ z, K z * sample γ W (atPair F (x z) (y z)) q ∂μ) atTop
      (𝓝 (∫ z, K z * localLimit γ W (atPair F (x z) (y z)) ∂μ)) := by
  obtain ⟨B,hB⟩ := h.2.1
  refine tendsto_integral_of_dominated_convergence (fun z => |K z| * B)
    (fun q => hi.aestronglyMeasurable.mul (sample_meas hw hF hx hy q).aestronglyMeasurable)
    (hi.abs.mul_const _) (fun q => ae_of_all _ fun z => ?_)
    (ae_of_all _ fun z => (h.tendsto _ _).const_mul _)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hB _ _ _) (abs_nonneg _)

lemma PairLimit.integrable [∀ q, IsProbabilityMeasure (γ q)] (h : PairLimit γ W F)
    (hw : ∀ q, Measurable (W q)) (hF : Continuous (Function.uncurry F))
    (hx : Measurable x) (hy : Measurable y) (hi : Integrable K μ) (q : ℕ) :
    Integrable (fun z => K z * sample γ W (atPair F (x z) (y z)) q) μ := by
  obtain ⟨B,hB⟩ := h.2.1
  exact hi.mul_bdd (c := B) (sample_meas hw hF hx hy q).aestronglyMeasurable
    (ae_of_all _ fun _ => hB _ _ _)

variable {D : DCutoff} {Δ a s : ℝ} (hd : 1 ≤ 2*Δ) (hs : 0 < s) (ht : s ≤ 1)
  (ha : 0 < a) (α : ℝ) (b : R3)

lemma window_cont (D : DCutoff) :
    Continuous (Function.uncurry (windowK D hd hs.le ha α b)) := by
  have hv := truncated_vf ha α b
  have h := Ward1.KK_cont (C₀ := D.shellIntegral hd hs.le)
    (fun ν => (hv.smooth ν).continuous) ((continuous_const (y := Δ)).mul hv.σc)
  let U := fun p : E3 × E3 => (KK (truncated ha α b) (fun z => Δ * sigma ha α b z) (D.shellIntegral hd hs.le) p.1 : E3 → ℝ) p.2
  have hh : Continuous U := h
  have hh2 : Continuous (fun p : E3 × E3 => U (p.2,p.1)) := hh.comp (continuous_snd.prodMk continuous_fst)
  exact hh.add hh2

include ht in
lemma window_range (D : DCutoff) (x y : E3) (h : s⁻¹ < ‖x-y‖) :
    (KK (truncated ha α b) (fun z => Δ * sigma ha α b z) (D.shellIntegral hd hs.le) x :
      E3 → ℝ) y = 0 := by
  have e := window_far D hd hs.le ht (p := 4*s⁻¹) (by field_simp; exact le_rfl)
    (z := x-y) (by linarith)
  have he (ν) : (pd ν (D.shellIntegral hd hs.le) : E3 → ℝ) (x-y) = 0 := by
    rw [pd_apply,e.fderiv_eq]; simp
  simp [Ward1.KK_apply,he,e.eq_of_nhds]

include ht in
lemma window_compact (D : DCutoff) :
    HasCompactSupport (Function.uncurry (windowK D hd hs.le ha α b)) := by
  let R := a/4 + s⁻¹
  have hh (x y : E3) (h : R < ‖x‖ ∨ R < ‖y‖) :
      (KK (truncated ha α b) (fun z => Δ * sigma ha α b z) (D.shellIntegral hd hs.le) x :
        E3 → ℝ) y = 0 := by
    by_cases hx : a/4 ≤ ‖euclid x‖
    · obtain ⟨h1,h2⟩ := truncated_outside ha α b hx
      simp [Ward1.KK_apply,h1,h2]
    apply window_range hd hs ht ha α b
    have hu : ‖x‖ ≤ ‖euclid x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (euclid x) i
    rw [norm_sub_rev]
    unfold R at h
    rcases h with h|h <;> linarith [norm_sub_norm_le y x,inv_pos.mpr hs]
  refine HasCompactSupport.intro ((isCompact_closedBall (0:E3) R).prod
    (isCompact_closedBall (0:E3) R)) ?_
  rintro ⟨x,y⟩ h
  have hv : R < ‖x‖ ∨ R < ‖y‖ := by
    simp only [Set.mem_prod,Metric.mem_closedBall,dist_zero_right] at h
    exact or_iff_not_imp_left.mpr fun hx => lt_of_not_ge fun hy => h ⟨le_of_not_gt hx,hy⟩
  rw [Function.uncurry_apply_pair,windowK,DD,hh x y hv,hh y x hv.symm,zero_add]

end
end ConformalPhi4.Limit
