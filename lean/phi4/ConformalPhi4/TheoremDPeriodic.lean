import ConformalPhi4.TheoremDImages

/-! Smooth Gaussian paths on a cubic torus, built from one common white noise. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open Reveal

variable {a : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (G : GF H) (ha : 0 < a)

def wrap (G : GF H) (ha : 0 < a) (ξ : Xc) : Sm :=
  ⟨images a (G.I ξ : E3 → ℝ),images_smooth ha _ (G.I_cpt ξ)⟩

theorem measurable_wrap : Measurable (wrap G ha) := by
  apply meas_iff.mpr
  intro x
  obtain ⟨s,hs⟩ := finite_images ha G.K.cpt x
  have he (ξ) : (wrap G ha ξ : E3 → ℝ) x = ∑ z ∈ s, (G.I ξ : E3 → ℝ) (x+move a z) :=
    tsum_eq_sum fun z hz => G.I_supp (hs z hz x (Metric.mem_ball_self zero_lt_one))
  simp only [he]
  exact Finset.measurable_sum _ fun z _ => (ev_meas_at _).comp G.I_meas

lemma wrap_periodic (ξ : Xc) : wrap G ha ξ ∈ periodicSet a :=
  fun x z => images_periodic a (G.I ξ : E3 → ℝ) (WithLp.ofLp x) z

variable [CompleteSpace H]

private lemma white_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) (k : ι → H) :
    G.Li (∑ z ∈ s, r z • k z) =ᵐ[stdγ ℕ] fun ξ => ∑ z ∈ s, r z * G.Li (k z) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [G.Li_comb 0 0 (0:H) 0] with ξ h
    simpa using h
  | insert z s hz ih =>
    filter_upwards [G.Li_comb (r z) 1 (k z) (∑ i ∈ s, r i • k i),ih] with ξ h h'
    simpa only [sum_insert hz,one_smul,one_mul,h'] using h

theorem wrap_eval (x : R3) :
    (fun ξ => eval (wrap G ha ξ) x) =ᵐ[stdγ ℕ] G.Li (images a G.K.k (WithLp.ofLp x)) := by
  let y := WithLp.ofLp x
  obtain ⟨s,hs⟩ := finite_images ha G.K.cpt y
  let k := fun z => G.K.k (y+move a z)
  have hk (z) (hz : z ∉ s) : k z = 0 := hs z hz y (Metric.mem_ball_self zero_lt_one)
  have he (z) : ∀ᵐ ξ ∂stdγ ℕ, (G.I ξ : E3 → ℝ) (y+move a z) = G.Li (k z) ξ :=
    G.pw_Li [] _
  filter_upwards [ae_all_iff.mpr he,white_sum G s (fun _ => 1) k] with ξ he' h
  change (∑' z, (G.I ξ : E3 → ℝ) (y+move a z)) = G.Li (∑' z, k z) ξ
  rw [tsum_eq_sum (s := s) (fun z hz => G.I_supp (hk z hz)),tsum_eq_sum hk]
  simp only [one_mul,one_smul] at h
  simp only [he',h]

theorem wrap_gaussian : IsGaussianProcess (fun x ξ => eval (wrap G ha ξ) x) (stdγ ℕ) := by
  classical
  refine ⟨fun I => ⟨isGaussian_of_map_eq_gaussianReal fun l => ?_⟩⟩
  let k := fun i : I => images a G.K.k (WithLp.ofLp i.val)
  let r := fun i : I => l (Pi.single i 1)
  let v := ∑ i : I, r i • k i
  refine ⟨0, (‖v‖ ^ 2).toNNReal, ?_⟩
  have hm : Measurable (fun ξ => I.restrict (fun x => eval (wrap G ha ξ) x)) :=
    measurable_pi_lambda _ fun i => (ev_meas_at _).comp (measurable_wrap G ha)
  rw [Measure.map_map l.continuous.measurable hm, ← G.Li_law v]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr (fun i : I => wrap_eval G ha i.val), white_sum G univ r k]
    with ξ hξ hv
  let u := I.restrict (fun x => eval (wrap G ha ξ) x)
  change l u = G.Li (∑ i : I, r i • k i) ξ
  rw [hv,← ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => ℝ) l u]
  refine sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,
    show Pi.single i (u i) = u i • (Pi.single i 1 : I → ℝ) by
      funext j; by_cases h : j = i <;> simp [h],map_smul,smul_eq_mul,mul_comm]
  exact congrArg (r i * ·) (hξ i)

theorem gaussian_of_images {L M q : ℕ} {D : DCutoff} {Δ : ℝ} (hs : a = side L M q)
    (hc : ∀ x y : R3, (∑' z : Grid,
      ⟪G.K.k (WithLp.ofLp x + move a z), G.K.k (WithLp.ofLp y + move a z)⟫_ℝ) =
      D.P Δ ((L:ℝ)^M)⁻¹ 1 (x-y)) :
    D.Gaussian Δ L M q ((stdγ ℕ).map (wrap G ha)) := by
  subst a
  have hm := measurable_wrap G ha
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ⟨fun I => ⟨?_⟩⟩,
    fun x => ?_,fun x y => ?_,?_⟩
  · have hI : Measurable (fun φ => I.restrict (fun x => eval φ x)) :=
      measurable_pi_lambda _ fun i => ev_meas_at _
    rw [Measure.map_map hI hm]
    exact ((wrap_gaussian G ha).hasGaussianLaw I).isGaussian_map
  · rw [integral_map (f := fun φ => eval φ x) hm.aemeasurable (ev_meas_at (WithLp.ofLp x)).aestronglyMeasurable]
    exact (integral_congr_ae (wrap_eval G ha x)).trans (G.Li_mean _)
  · have hxy : Measurable (fun φ => eval φ x * eval φ y) := (ev_meas_at _).mul (ev_meas_at _)
    rw [integral_map hm.aemeasurable hxy.aestronglyMeasurable]
    refine (integral_congr_ae ((wrap_eval G ha x).mul (wrap_eval G ha y))).trans ?_
    simp only [Pi.mul_apply]
    rw [G.Li_integral_mul,inner_images ha G.K.cpt]
    refine tsum_congr fun z => ?_
    rw [show x-y+shift (side L M q) z = x+shift (side L M q) z-y by abel]
    exact hc _ _
  · exact (ae_map_iff hm.aemeasurable (measurable_periodicSet _)).mpr
      (Eventually.of_forall (wrap_periodic G ha))

end
end ConformalPhi4.Flow.FC.DCutoff
