import ConformalPhi4.Limit.Weak

/-! 对称性给出的非退化下界，在取体积极限前成立。 -/
open MeasureTheory ProbabilityTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS.FluctuationLaw

variable {D : DCutoff} {Δ g μ : ℝ} {L n m q : ℕ} {γ : Measure Sm}

theorem gaussian_even (law : D.Gaussian Δ L m q γ) :
    γ.map (fun ζ => -ζ) = γ := by
  have hm : Measurable (fun ζ : Sm => -ζ) := measurable_neg
  have H : IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x) γ :=
    law.2.1.comp_right euclid
  have hg : IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x)
      (γ.map (fun ζ => -ζ)) := by
    refine ⟨fun I => ⟨?_⟩⟩
    have hev : Measurable (fun φ : Sm => I.restrict (φ : E3 → ℝ)) :=
      measurable_pi_lambda _ fun x => ev_meas_at x
    rw [Measure.map_map hev hm]
    have h := ((H.smul (fun _ => -1)).hasGaussianLaw I).isGaussian_map
    simp only [neg_one_smul] at h
    exact h
  have hz (x : E3) : ∫ φ, (φ : E3 → ℝ) x ∂γ = 0 := law.2.2.1 (euclid x)
  refine BMS.centeredGaussianSm_ext hg H (fun x => ?_) hz (fun x y => ?_)
  · rw [integral_map hm.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    change (∫ ζ, -(ζ : E3 → ℝ) x ∂γ) = 0
    rw [integral_neg,hz,neg_zero]
  · have hm' : Measurable fun φ : Sm => (φ : E3 → ℝ) x * (φ : E3 → ℝ) y :=
      (ev_meas_at x).mul (ev_meas_at y)
    rw [integral_map hm.aemeasurable hm'.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ζ => neg_mul_neg _ _)

lemma V_even (D : DCutoff) (Δ g μ a : ℝ) (φ : Sm) : D.V Δ g μ a (-φ) = D.V Δ g μ a φ := by
  unfold DCutoff.V
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he : eval (-φ) x = -eval φ x := rfl
  simp only [he,wick4,wick2,neg_sq]; ring

theorem gibbs_jensen (hL : 1 ≤ L) (hg : 0 < g) (law : D.Gaussian Δ L m q γ)
    (μ a : ℝ) {j : E3 → ℝ} (hj : Ward1.BC j) :
    (∫ ζ, Real.exp (-D.V Δ g μ a ζ) ∂γ) ≤ ∫ φ, gibbs D Δ g μ a j φ ∂γ := by
  let F := gibbs D Δ g μ a j
  have hi := gibbs_integrable hL hg law μ a hj
  have hm : Measurable (fun ζ : Sm => -ζ) := measurable_neg
  have hm' : Measurable F :=
    ((D.measurable_V ..).neg.add (Ward1.Jf_meas hj)).exp
  have hneg : Integrable (fun ζ => F (-ζ)) γ := by
    have h : Integrable F (γ.map (fun ζ => -ζ)) := by rw [gaussian_even law]; exact hi
    exact h.comp_measurable hm
  have he : (∫ ζ, F (-ζ) ∂γ) = ∫ ζ, F ζ ∂γ := by
    rw [← integral_map hm.aemeasurable hm'.aestronglyMeasurable,gaussian_even law]
  have h (ζ : Sm) : Real.exp (-D.V Δ g μ a ζ) ≤ (F ζ + F (-ζ))/2 := by
    have e : smearSource j (-ζ) = -smearSource j ζ := by
      unfold smearSource
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x => mul_neg _ _)
    unfold F
    rw [gibbs,gibbs,V_even,e,Real.exp_add,Real.exp_add,← mul_add,mul_div_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos _).le
      (by linarith [Real.add_one_le_exp (smearSource j ζ),Real.add_one_le_exp (-smearSource j ζ)])
  have := law.1
  refine (integral_mono (D.integrable_density hg Δ μ a) ((hi.add hneg).div_const 2) h).trans_eq ?_
  change (∫ ζ, (F ζ + F (-ζ))/2 ∂γ) = ∫ ζ, F ζ ∂γ
  rw [integral_div,integral_add (show Integrable F γ from hi) hneg,he]
  ring

theorem cut_jensen (hL : 1 ≤ L) (hg : 0 < g) {ν : Law} (h : D.IsCut Δ g μ L n m q ν)
    {f : Test} (hf : HasCompactSupport f) : 1 ≤ Abstract.lap ν f := by
  obtain ⟨γ,law⟩ := D.exists_gaussian Δ hL (n+m) q
  have := law.1
  rw [Abstract.lap,(cut_laplace hL hg h law hf).2]
  exact (one_le_div (integral_exp_pos (D.integrable_density hg Δ μ _))).mpr
    (gibbs_jensen hL hg law _ _ (bareSource_BC
      (pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) n) Δ hf))

theorem vol_jensen (hL : 1 ≤ L) (hg : 0 < g) {ν : ℕ → Law}
    (h : ∀ q, D.IsCut Δ g μ L n m q (ν q)) {f : Test} (hf : HasCompactSupport f)
    {z : ℝ} (ht : Tendsto (fun q => Abstract.lap (ν q) f) atTop (𝓝 z)) : 1 ≤ z :=
  ge_of_tendsto ht (Eventually.of_forall fun q => cut_jensen hL hg (h q) hf)

end
end ConformalPhi4.Limit
