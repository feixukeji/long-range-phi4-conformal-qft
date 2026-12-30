import ConformalQFT.Tilt
import ConformalQFT.Laplace
import ConformalQFT.Twist

/-! Positive-time observables in a growing box. The identification of the
law needs convergence only on single real, compactly supported tests. -/
open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped ComplexConjugate ComplexOrder
namespace ConformalQFT
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1500000

variable {ι : Type} {l : Filter ι} {ν : Law} {Δ : ℝ}

theorem reflection_limit [l.NeBot] [IsProbabilityMeasure ν]
    (hi : IsScaleInvariantField Δ ν)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (θ : ∀ i, Ω i → Ω i) (X : ∀ i, Test → Ω i → ℝ)
    (hm : ∀ i, Measurable (θ i))
    (hX : ∀ i (f : Test), HasCompactSupport f → Measurable (X i f))
    (hlin : ∀ i (f g : Test), HasCompactSupport f → HasCompactSupport g →
      ∀ t : ℝ, ∀ ω, X i (t • (f - Plane.time.test g)) ω =
        t * (X i f ω - X i g (θ i ω)))
    (ht : ∀ f : Test, HasCompactSupport f →
      (∀ᶠ i in l, Integrable (fun ω => Real.exp (X i f ω)) (μ i)) ∧
      Tendsto (fun i => ∫ ω, Real.exp (X i f ω) ∂μ i) l (𝓝 (∫ φ, Real.exp (φ f) ∂ν)))
    (hp : ∀ (n : ℕ) (f : Fin n → LocalTest Plane.time.side) (a : Fin n → ℂ),
      ∀ᶠ i in l, 0 ≤ ∫ ω, conj (∑ j, a j * phase (X i (f j).val (θ i ω))) *
        (∑ j, a j * phase (X i (f j).val ω)) ∂μ i) :
    ReflectionPositive ν := by
  refine reflection_of_characters ν (Plane.preserves hi) (all_planes hi ?_)
  intro n f a F
  let y (j : Fin n) := (f j).val
  let W (j : Fin n) (φ : Config) := character (y j) φ
  let V (i : ι) (j : Fin n) (ω : Ω i) := phase (X i (y j) ω)
  have hI (j k) : Integrable (fun φ => conj (W j (Plane.time.reflect φ)) * W k φ) ν := by
    have hc : Continuous Plane.time.reflect := act_continuous _
    exact Integrable.of_bound ((Complex.continuous_conj.comp
      ((character_continuous _).comp hc)).mul (character_continuous _)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simp [W,character,Complex.norm_exp_ofReal_mul_I])
  have hJ (i j k) : Integrable (fun ω => conj (V i j (θ i ω)) * V i k ω) (μ i) := by
    have hm' (j) : Measurable (V i j) :=
      (show Measurable phase by unfold phase; fun_prop).comp (hX i _ (f j).property.1)
    exact Integrable.of_bound ((Complex.continuous_conj.measurable.comp
      ((hm' j).comp (hm i))).mul (hm' k)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simp [V,phase,Complex.norm_exp_ofReal_mul_I])
  have hlim (j k : Fin n) : Tendsto (fun i => gram (μ i) (θ i) (V i) j k) l
      (𝓝 (gram ν Plane.time.reflect W j k)) := by
    let Y (φ : Config) := φ (y k) - φ (Plane.time.test (y j))
    let Z (i : ι) (ω : Ω i) := X i (y k) ω - X i (y j) (θ i ω)
    let p (t : ℝ) : Test := t • (y k - Plane.time.test (y j))
    have hcomp (t) : HasCompactSupport (p t) := by
      have hh : HasCompactSupport (Plane.time.test (y j)) := by
        have h0 : Plane.time.shift = 0 := by simp [Plane.shift,Plane.time]
        have heq : ⇑(Plane.time.test (y j)) = y j ∘ Plane.time.linear.toHomeomorph := by
          funext x
          rw [Plane.test_apply,Plane.θ,h0,add_zero]
          rfl
        rw [heq]
        exact (f j).property.1.comp_homeomorph _
      exact HasCompactSupport.smul_left (f := fun _ => t) ((f k).property.1.sub hh)
    have eq (i t ω) : X i (p t) ω = t * Z i ω :=
      hlin i _ _ (f k).property.1 (f j).property.1 t ω
    have ey (φ : Config) (t) : φ (p t) = t * Y φ := by
      simp only [p,Y,map_smul,map_sub,smul_eq_mul]
    have hl := characteristic_of_laplace (l := l) (μ := μ) (X := Z) (ν := ν) (Y := Y)
      (fun t => by simpa only [integrableExpSet,mem_ofPred_eq,ey] using he (p t))
      (fun t => by simpa only [integrableExpSet,mem_ofPred_eq,eq] using (ht _ (hcomp t)).1)
      (fun t => by simpa only [mgf,ey,eq] using (ht _ (hcomp t)).2)
    change Tendsto (fun i => ∫ ω, conj (phase (X i (y j) (θ i ω))) * phase (X i (y k) ω) ∂μ i)
      l (𝓝 (∫ φ, conj (phase (φ (Plane.time.test (y j)))) * phase (φ (y k)) ∂ν))
    simp only [phase_diff]
    exact hl
  have hnn : 0 ≤ form ν Plane.time.reflect F F := by
    unfold form F
    rw [gram_eval hI]
    exact quadratic_limit a hlim ((hp n f a).mono fun i h => h.trans_eq (gram_eval (hJ i) a))
  exact ⟨(Complex.nonneg_iff.mp hnn).2.symm,(Complex.nonneg_iff.mp hnn).1⟩

namespace Sample

def observe (Δ Λ : ℝ) (f : Test) (ω : Sample) :=
  ∫ x, Λ^(Δ-3) * f (Λ⁻¹ • x) * ω x

lemma observe_meas (Δ Λ : ℝ) (f : Test) : Measurable (observe Δ Λ f) := by
  have h := integral_local MeasurableSet.univ (fun x t => Λ^(Δ-3) * f (Λ⁻¹ • x) * t)
    (by unfold Function.uncurry; fun_prop)
  simp only [setIntegral_univ] at h
  exact h.mono (onSet_le _) le_rfl

lemma obs_int (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) {f : Test} (hf : HasCompactSupport f)
    (ω : Sample) : Integrable (fun x => Λ^(Δ-3) * f (Λ⁻¹ • x) * ω x) := by
  have h := hf.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero hΛ.ne'))
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
    ((h.mul_left (f := fun _ => Λ^(Δ-3))).mul_right)

lemma time_linear (x : R3) : Plane.time.θ x = Plane.time.linear x := by
  simp [Plane.θ,Plane.shift,Plane.time]

lemma obs_reflect (Δ Λ : ℝ) (f : Test) (ω : Sample) :
    observe Δ Λ (Plane.time.test f) ω = observe Δ Λ f (bounce Plane.time ω) := by
  let A := Plane.time.linear
  have hv := A.measurePreserving
  unfold observe
  rw [← hv.integral_comp (g := fun x => Λ^(Δ-3) * f (Λ⁻¹ • x) * bounce Plane.time ω x)
    A.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Plane.test_apply,bounce_apply,time_linear,map_smul,A,Plane.linear,
    Submodule.reflection_reflection]

lemma obs_line (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (f g : Test)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (t : ℝ) (ω : Sample) :
    observe Δ Λ (t • (f - Plane.time.test g)) ω =
      t * (observe Δ Λ f ω - observe Δ Λ g (bounce Plane.time ω)) := by
  have ht : HasCompactSupport (Plane.time.test g) := by
    have e : ⇑(Plane.time.test g) = g ∘ Plane.time.linear.toHomeomorph := by
      funext x
      rw [Plane.test_apply,time_linear]; rfl
    rw [e]
    exact hg.comp_homeomorph _
  rw [← obs_reflect,observe,observe,observe,
    ← integral_sub (obs_int Δ hΛ hf ω) (obs_int Δ hΛ ht ω),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Λ^(Δ-3) * (t * (f _ - Plane.time.test g _)) * ω x = _
  ring

lemma observe_local (Δ : ℝ) {Λ T : ℝ} (hΛ : 0 < Λ) (f : LocalTest Plane.time.side)
    (h : tsupport f.val ⊆ Metric.closedBall 0 (T/Λ/2)) :
    Measurable[onSet (halfBox T)] (observe Δ Λ f.val) := by
  have e : observe Δ Λ f.val =
      fun ω : Sample => ∫ x in halfBox T, Λ^(Δ-3) * f.val (Λ⁻¹ • x) * ω x := by
    funext ω
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have hn : Λ⁻¹ • x ∉ tsupport f.val := by
      intro hy
      have ht := (Plane.time_side _).mp (f.property.2 hy)
      rw [PiLp.smul_apply,smul_eq_mul] at ht
      have ht' := pos_of_mul_pos_right ht (inv_pos.mpr hΛ).le
      have hs := mem_closedBall_zero_iff.mp (h hy)
      rw [norm_smul_of_nonneg (inv_pos.mpr hΛ).le,inv_mul_le_iff₀ hΛ] at hs
      have hr : ‖x‖ ≤ T/2 := hs.trans_eq (by field_simp)
      have hi (i) : -T/2 ≤ x i ∧ x i ≤ T/2 := by
        rw [neg_div]
        exact abs_le.mp ((Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le x i).trans hr))
      exact hx ⟨⟨ht'.le,(hi 0).2⟩,hi 1,hi 2⟩
    simp [image_eq_zero_of_notMem_tsupport hn]
  rw [e]
  exact integral_local (compact_halfBox T).measurableSet
    (fun x t => Λ^(Δ-3) * f.val (Λ⁻¹ • x) * t) (by unfold Function.uncurry; fun_prop)

end Sample
end
end ConformalQFT
