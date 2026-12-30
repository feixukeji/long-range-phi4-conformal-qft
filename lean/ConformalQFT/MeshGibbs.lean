import ConformalQFT.MeshLocal
import ConformalQFT.MeshConditional
import ConformalQFT.MeshJoint
import ConformalQFT.SpinGibbs

/-! Passage of the signed box to the ordinary infinite-volume DLR equations.
For the resampling calculation the exterior is padded with zero, so that
no image of an updated site is inadvertently held fixed. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 SpinCompact SpinStates Griffiths
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1400000

lemma precision_even (s : ℝ) (N : ℕ) (z : Site) : precision s N (-z) = precision s N z := by
  simp only [precision,discrete,harmonic,Pi.neg_apply,Int.cast_neg,mul_neg,
    Finset.sum_neg_distrib,Real.cos_neg]

lemma twisted_local (s g m : ℝ) (N : ℕ) :
    twistedLaw s g m N = localLaw s g m (restriction (precision s N) (cube (N/2))) 0 := by
  have he : restriction (precision s N) (cube (N/2)) = operator N s := rfl
  rw [he,localLaw,twistedLaw]
  exact congrArg (Measure.tilted MeasureTheory.volume) (funext fun x => by
    simp [action,logDensity,sub_eq_add_neg])

lemma local_specification (s g m : ℝ) (E : Finset Site) (σ : Spin) :
    localLaw s g m (limiting s E) (Spec.field s 0 E σ) = specification s g m 0 E σ := by
  refine congrArg (Measure.tilted MeasureTheory.volume) (funext fun x => ?_)
  simp only [logDensity,quadratic,limiting,Matrix.of_apply,Spec.field,energy,
    Finset.sum_sub_distrib]
  ring

lemma padded_identity (s : ℝ) {g : ℝ} (hg : 0 < g) (m : ℝ)
    {N : ℕ} {E : Finset Site} (hE : E ⊆ cube (N/2)) (f : Spin →ᵇ ℝ) :
    (∫ σ, update s g m E f (internal s N E,σ,external s N E σ) ∂paddedLaw s g m N) =
      ∫ σ, f σ ∂paddedLaw s g m N := by
  rw [paddedLaw,twisted_local]
  exact finite_update (precision_even s N) s hg m hE f

variable {N : ℕ → ℕ} {s g m : ℝ} {π : State}

theorem limit_identity (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (hN : ∀ n, Odd (N n)) (ht : Tendsto N atTop atTop)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᶠ n in atTop, ExpBound (paddedLaw s g m (N n)) 1 C)
    (hw : StateLimit (fun n => paddedLaw s g m (N n)) atTop π)
    (E : Finset Site) (f : Spin →ᵇ ℝ) :
    (∫ σ, (∫ t, f (replace E σ t) ∂specification s g m 0 E σ) ∂π) = ∫ σ, f σ ∂π := by
  have := hw.1
  let μ (n) := paddedLaw s g m (N n)
  have hp : ∀ n, IsProbabilityMeasure (μ n) := fun n => padded_probability (hN n) s hg m
  have hb' := limit_exp hw (Eventually.of_forall hp) hb
  let U : (Matrix E E ℝ × Spin × Space E) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_update s hg m E f)
      ‖f‖ (update_bound s hg m E f)
  have h := joint_law_limit (μ := μ) hs hC hN ht (hb.mono fun _ hi => Spec.first_moment hi)
    (Spec.first_moment hb') hw E U
  have hv := tendsto_nhds_unique_of_eventuallyEq h (hw.2 f)
    ((cube_exhaust ht E).mono fun n hn => padded_identity s hg m hn f)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun σ => ?_)) hv
  change _ = update s g m E f (limiting s E,σ,Spec.field s 0 E σ)
  simp only [update,local_specification]

/-- A local Laplace limit of twisted boxes has no residual boundary
field in its conditional densities. -/
theorem gibbs_limit (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (hN : ∀ n, Odd (N n)) (ht : Tendsto N atTop atTop)
    (hl : ∀ (E : Finset Site) (a : E → ℝ), ∃ r : ℝ, Tendsto
      (fun n => ∫ σ, Real.exp (linear a σ) ∂signedLaw s g m (hN n)) atTop (𝓝 r)) :
    ∃ π : State, Gibbs s g m π ∧ StateLimit (fun n => signedLaw s g m (hN n)) atTop π ∧
      (∀ z, MeasurePreserving (SpinTemper.shift z) π π) ∧ MeasurePreserving Neg.neg π π ∧
      (∀ b, ∃ C > (0:ℝ), ExpBound π b C) ∧
      (∀ (E : Finset Site) (a : E → ℝ), Integrable (fun σ => Real.exp (linear a σ)) π ∧
        Tendsto (fun n => ∫ σ, Real.exp (linear a σ) ∂signedLaw s g m (hN n)) atTop
          (𝓝 (∫ σ, Real.exp (linear a σ) ∂π))) ∧
      ∀ n : ℕ, ∀ x : Fin n → Site, Integrable (fun σ => ∏ j, σ (x j)) π ∧
        Tendsto (fun i => ∫ σ, ∏ j, σ (x j) ∂signedLaw s g m (hN i)) atTop
          (𝓝 (∫ σ, ∏ j, σ (x j) ∂π)) := by
  obtain ⟨P,hw,hp,hstat,hrev,hb,hl',hm⟩ := stationary_limit hN ht hg hl
  have := hw.1
  obtain ⟨C,_,hc⟩ := signed_bound hN hg hl 1
  obtain ⟨M,hM,he⟩ := hb 1
  exact ⟨P,Spec.gibbs hs hg hstat hM.le he
    (limit_identity hs hg hN ht (le_max_of_le_left zero_le_one)
      (hc.mono fun n h => padded_exp_bound (hN n) hg h) hp),hw,hstat,hrev,hb,hl',hm⟩

end
end ConformalQFT.Lattice.Mesh
