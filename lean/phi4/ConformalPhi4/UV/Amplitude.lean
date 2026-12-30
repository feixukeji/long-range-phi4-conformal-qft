import ConformalPhi4.UV.Statement
import ConformalPhi4.Determined

/-! 参考白噪声核归一化引起的场振幅变化。 -/
open MeasureTheory
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV
noncomputable section

variable {μ : Law} {Δ t : ℝ}

theorem amplitude_meas (t : ℝ) : Measurable (fun φ : Field R3 => t • φ) :=
  (continuous_const_smul t).measurable

theorem amplitude_ev (t : ℝ) (φ : Field R3) (f : 𝓢(R3,ℝ)) :
    (t • φ) f = φ (t • f) := by rw [map_smul]; rfl

theorem amplitude_map (t : ℝ) (μ : Law) {n : ℕ} (f : Fin n → 𝓢(R3,ℝ)) :
    (amplify t μ).map (fun φ i => φ (f i)) =
      μ.map (fun φ i => φ (t • f i)) := by
  have hm : Measurable (fun φ : Field R3 => fun i => φ (f i)) :=
    measurable_pi_lambda _ fun i => (WeakDual.eval_continuous (f i)).measurable
  rw [amplify,Measure.map_map hm (amplitude_meas t)]
  exact congrArg (fun T => μ.map T) (funext fun φ => funext fun i => amplitude_ev t φ _)

theorem amplitude_invariant (t : ℝ) (h : IsScaleInvariantField Δ μ) :
    IsScaleInvariantField Δ (amplify t μ) := by
  constructor
  · intro c n f g hg
    rw [amplitude_map,amplitude_map]
    apply h.transl c
    intro i x
    change t * g i x = t * f i (x - c)
    rw [hg]
  · intro A n f g hg
    rw [amplitude_map,amplitude_map]
    apply h.rot A
    intro i x
    change t * g i x = t * f i (A x)
    rw [hg]
  · intro r hr n f g hg
    rw [amplitude_map,amplitude_map]
    apply h.scale r hr
    intro i x
    change t * g i x = _ * (t * f i (r⁻¹ • x))
    rw [hg,mul_left_comm]

theorem amplitude_nonGaussian (ht : 0 < t) (h : NonGaussian μ) :
    NonGaussian (amplify t μ) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨t⁻¹ • f,fun m v => ?_⟩
  have he : (fun φ : Field R3 => φ (t⁻¹ • f)) ∘ (fun φ => t • φ) =
      (fun φ : Field R3 => φ f) := by
    funext φ
    simp only [Function.comp_apply,amplitude_ev,smul_inv_smul₀ ht.ne']
  rw [amplify,Measure.map_map (WeakDual.eval_continuous _).measurable (amplitude_meas _),he]
  exact hf m v

abbrev Correlations := ∀ n : ℕ, (Fin n → R3) → ℝ

def rescale (t : ℝ) (S : Correlations) : Correlations := fun n x => t^n * S n x

variable {S : Correlations}

theorem rescale_correlations (t : ℝ) (h : HasPointwiseCorrelations μ S) :
    HasPointwiseCorrelations (amplify t μ) (rescale t S) := by
  have prod (n) (f : Fin n → 𝓢(R3,ℝ)) (x : Fin n → R3) :
      (∏ i, f i (x i)) * rescale t S n x =
      (∏ i, (t • f i) (x i)) * S n x := by
    change _ = (∏ i, t * f i (x i)) * S n x
    rw [rescale,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  have meas (n) (f : Fin n → 𝓢(R3,ℝ)) : Measurable (fun φ : Field R3 => ∏ i, φ (f i)) :=
    (continuous_finsetProd _ (fun i _ => WeakDual.eval_continuous (f i))).measurable
  constructor
  · exact fun n => continuousOn_const.mul (h.cont n)
  · intro n f
    simp_rw [prod n f]
    exact h.integrable n (fun i => t • f i)
  · intro n f
    rw [amplify,integrable_map_measure (meas n f).aestronglyMeasurable
      (amplitude_meas _).aemeasurable]
    simpa only [Function.comp_def,amplitude_ev] using
      h.integrable_moment n (fun i => t • f i)
  · intro n f
    rw [amplify,integral_map (amplitude_meas _).aemeasurable (meas n f).aestronglyMeasurable]
    simp_rw [amplitude_ev,prod n f]
    exact h.moment n (fun i => t • f i)

theorem rescale_conformal (t : ℝ) (h : GloballyConformal Δ S) :
    GloballyConformal Δ (rescale t S) := by
  intro n f hf x y hx hy
  rw [rescale,rescale,h n f hf x y hx hy,mul_left_comm]

end
end ConformalPhi4.Flow.FC.UV
