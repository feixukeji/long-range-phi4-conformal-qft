import ConformalPhi4.Limit.VariationJet

/-! 有限周期高斯积分的移动与二阶微分。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (BC UM Jf Vf Gf V1 v1 v2 v0 int_bc)
variable {Q : Measure Sm} [IsProbabilityMeasure Q] {C : Sm} {j χ : E3 → ℝ} {g μ c : ℝ}

lemma moved_dominated (h : Ward1.GF Q id C) (hj : BC j) (hχ : BC χ) (h₀ : ∀ y, 0 ≤ χ y)
    (hg : 0 < g) (μ c : ℝ) (k : Sm) (R : ℝ) :
    ∃ U : Sm → ℝ, AllMom Q U ∧ ∀ t : ℝ, |t| ≤ R → ∀ φ,
      |Gf j χ g μ c (φ+t • k)| ≤ U φ := by
  obtain ⟨A,hA⟩ := Ward1.v0_below hg μ c
  let B := R * |Jf j k| + ∫ y, χ y * A
  refine ⟨_,(Ward1.um_expJ h hj).const_mul (Real.exp B),fun t ht φ => ?_⟩
  have hv : ∫ y, χ y * (-A) ≤ Vf χ g μ c (φ+t • k) :=
    integral_mono (int_bc hχ continuous_const)
      (int_bc hχ ((Ward1.v0_cont g μ c).comp (sm_cont _))) fun y =>
        mul_le_mul_of_nonneg_left (hA _) (h₀ y)
  simp only [mul_neg,integral_neg] at hv
  rw [Gf,abs_of_pos (Real.exp_pos _),← Real.exp_add,Real.exp_le_exp,Ward1.Jf_line hj]
  have hu : t * Jf j k ≤ R * |Jf j k| := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  unfold B
  simp only [id_eq]; linarith

lemma moved_meas (hj : BC j) (hχ : BC χ) (g μ c : ℝ) (k : Sm) (t : ℝ) :
    Measurable fun φ : Sm => Gf j χ g μ c (φ+t • k) :=
  (Ward1.Gf_meas hj hχ).comp (measurable_add_const _)

lemma moved_integrable (h : Ward1.GF Q id C) (hj : BC j) (hχ : BC χ) (h₀ : ∀ y, 0 ≤ χ y)
    (hg : 0 < g) (μ c : ℝ) (k : Sm) (t : ℝ) :
    Integrable (fun φ => Gf j χ g μ c (φ+t • k)) Q := by
  obtain ⟨U,hU,hb⟩ := moved_dominated h hj hχ h₀ hg μ c k |t|
  exact (UM.integrable hU 0).mono' (moved_meas hj hχ g μ c k t).aestronglyMeasurable
    (ae_of_all _ (hb t le_rfl))

def moved (Q : Measure Sm) (w : Sm → ℝ) (k : Sm) (t : ℝ) : ℝ :=
  ∫ φ, w (φ+t • k) ∂Q

def varied (g μ c : ℝ) (χ j : E3 → ℝ) (k φ : Sm) :=
  directionOne g μ c χ j k φ ^ 2 - 2 * quadraticDir g μ c χ k φ

set_option maxHeartbeats 650000 in
lemma moved_twice (h : Ward1.GF Q id C) (hj : BC j) (hχ : BC χ) (h₀ : ∀ y, 0 ≤ χ y)
    (hg : 0 < g) (μ c : ℝ) {k : Sm} (hk : Cs k) :
    let w := Gf j χ g μ c
    (∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (moved Q w k) t) ∧
      HasDerivAt (moved Q w k) (∫ φ, w φ * directionOne g μ c χ j k φ ∂Q) 0 ∧
      HasDerivAt (deriv (moved Q w k)) (∫ φ, w φ * varied g μ c χ j k φ ∂Q) 0 := by
  intro w
  let G := fun (t : ℝ) (φ : Sm) => w (φ+t • k)
  let F := fun t φ => G t φ * lineD g μ c χ j k φ t
  let S := fun t φ => G t φ * (lineD g μ c χ j k φ t ^2 + lineDD g μ c χ k φ t)
  have h₁ (φ) (t) : HasDerivAt (fun s => G s φ) (F t φ) t := moved_deriv hj hχ g μ c k φ t
  have h₂ (φ) (t) : HasDerivAt (fun s => F s φ) (S t φ) t := by
    refine ((h₁ φ t).mul (lineD_deriv g μ c χ j k φ t)).congr_deriv ?_
    unfold F S; ring
  obtain ⟨U,hU,hb⟩ := moved_dominated h hj hχ h₀ hg μ c k 1
  obtain ⟨ha,hb',hc⟩ := coefficients_um h hχ h₀ g μ c j hk
  let B := fun φ => polyCap (directionOne g μ c χ j k φ) (quadraticDir g μ c χ k φ)
    (cubicDir g χ k φ) (quarticDir g χ k)
  have hB : AllMom Q B := ((UM.add ha.abs (UM.const_mul hb'.abs 2)).add
    (UM.const_mul hc.abs 6)).add (UM.const _)
  have hG (t) : Measurable (G t) := moved_meas hj hχ g μ c k t
  have hD (t) : Measurable (fun φ => lineD g μ c χ j k φ t) :=
    (((UM.meas_at ha 0).sub ((UM.meas_at hb' 0).const_mul (2*t))).sub
      ((UM.meas_at hc 0).const_mul (3*t^2))).sub measurable_const
  have hD' (t) : Measurable (fun φ => lineDD g μ c χ k φ t) :=
    (((UM.meas_at hb' 0).const_mul (-2)).sub
      ((UM.meas_at hc 0).const_mul (6*t))).sub measurable_const
  have hF (t) : Measurable (F t) := (hG t).mul (hD t)
  have hS (t) : Measurable (S t) := (hG t).mul (((hD t).pow_const 2).add (hD' t))
  let I := Metric.ball (0:ℝ) 1
  have hI (t) (ht : t ∈ I) : |t| ≤ 1 := by
    simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp ht).le
  have hv (φ) (t) (ht : t ∈ I) : |lineD g μ c χ j k φ t| ≤ B φ ∧
      |lineDD g μ c χ k φ t| ≤ B φ := poly_bounds _ _ _ _ (hI t ht)
  have H (t) (ht : t ∈ I) : Integrable (F t) Q ∧
      HasDerivAt (moved Q w k) (∫ φ, F t φ ∂Q) t := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := F)
      (bound := fun φ => U φ * B φ) (Metric.isOpen_ball.mem_nhds ht)
      (Eventually.of_forall fun s => (hG s).aestronglyMeasurable)
      (moved_integrable h hj hχ h₀ hg μ c k t) (hF t).aestronglyMeasurable
      (ae_of_all _ fun φ s hs => ?_) ((UM.mul hU hB).integrable 0)
      (ae_of_all _ fun φ s _ => h₁ φ s)
    have hg' : |G s φ| ≤ U φ := hb s (hI s hs) φ
    rw [Real.norm_eq_abs,show F s φ = G s φ * lineD g μ c χ j k φ s from rfl,abs_mul]
    exact mul_le_mul hg' (hv φ s hs).1 (abs_nonneg _) ((abs_nonneg _).trans hg')
  have h0 := H 0 (Metric.mem_ball_self one_pos)
  have He : deriv (moved Q w k) =ᶠ[𝓝 0] fun t => ∫ φ, F t φ ∂Q :=
    (eventually_mem_set.mpr (Metric.ball_mem_nhds _ one_pos)).mono fun t ht => (H t ht).2.deriv
  have h3 : HasDerivAt (fun t => ∫ φ, F t φ ∂Q) (∫ φ, S 0 φ ∂Q) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := S)
      (bound := fun φ => U φ * (B φ ^2 + B φ)) (Metric.ball_mem_nhds _ one_pos)
      (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) h0.1 (hS 0).aestronglyMeasurable
      (ae_of_all _ fun φ s hs => ?_) ((UM.mul hU ((UM.pow hB 2).add hB)).integrable 0)
      (ae_of_all _ fun φ s _ => h₂ φ s)).2
    have hg' : |G s φ| ≤ U φ := hb s (hI s hs) φ
    obtain ⟨hd,hd'⟩ := hv φ s hs
    unfold S
    rw [Real.norm_eq_abs,abs_mul]
    refine mul_le_mul hg' ((abs_add_le _ _).trans (add_le_add ?_ hd')) (abs_nonneg _)
      ((abs_nonneg _).trans hg')
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hd _
  refine ⟨(eventually_mem_set.mpr (Metric.ball_mem_nhds _ one_pos)).mono
    (fun t ht => (H t ht).2.differentiableAt),?_,?_⟩
  · simpa [F,G,lineD,polyD] using h0.2
  refine (h3.congr_of_eventuallyEq He).congr_deriv ?_
  exact integral_congr_ae (ae_of_all _ fun φ => by
    norm_num [S,G,lineD,lineDD,polyD,polyDD,varied,sub_eq_add_neg,neg_mul])

end
end ConformalPhi4.Limit
