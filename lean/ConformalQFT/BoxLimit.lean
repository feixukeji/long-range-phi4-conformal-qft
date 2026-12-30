import ConformalQFT.Approximation
import ConformalQFT.Increment

/-! The finite reflection matrices have no boundary error when the
positive-side tests fit in the half-box. -/
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate ComplexOrder
namespace ConformalQFT
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1500000

namespace Sample
variable {T s g v m Λ Δ : ℝ} {w : Twist.Index → ℝ}
    {μ : Measure Sample} [IsProbabilityMeasure μ]

def Twisted (μ : Measure Sample) (s T : ℝ) (w : Twist.Index → ℝ) :=
  GaussianCoordinates μ obs (fun x y => Twist.cov s T w (x-y))

theorem twisted_positive (hs : s ∈ Ioo (1/2:ℝ) 1) (hT : 0 < T)
    (hw : ∀ m, 0 ≤ w m) (hsum : Summable w) (ht : Twisted μ s T w)
    (hg : 0 < g) {F : Sample → ℂ} (hf : Measurable[onSet (halfBox T)] F)
    {B : ℝ} (hb : ∀ ω, ‖F ω‖ ≤ B) :
    0 ≤ ∫ ω, conj (F (bounce Plane.time ω)) * F ω ∂tilted μ T v g m :=
  onsite_positive hg ht (Twist.even_cov s T w) (Twist.reflect_cov s T w)
    (fun k x => Twist.positive hs hT hw hsum k (fun i => (x i).val)
      (fun i => (x i).property.1)) hf hb

theorem sums_positive (hs : s ∈ Ioo (1/2:ℝ) 1) (hT : 0 < T)
    (hw : ∀ m, 0 ≤ w m) (hsum : Summable w) (ht : Twisted μ s T w)
    (hg : 0 < g) (hΛ : 0 < Λ)
    {n : ℕ} (f : Fin n → LocalTest Plane.time.side) (a : Fin n → ℂ)
    (hfit : ∀ i, tsupport (f i).val ⊆ Metric.closedBall 0 (T/Λ/2)) :
    let F := fun ω => ∑ j, a j * phase (observe Δ Λ (f j).val ω)
    0 ≤ ∫ ω, conj (F (bounce Plane.time ω)) * F ω ∂tilted μ T v g m := by
  intro F
  refine twisted_positive hs hT hw hsum ht hg ?_ (B := ∑ j, ‖a j‖) ?_
  · let _ := onSet (halfBox T)
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul
      ((show Measurable phase by unfold phase; fun_prop).comp (observe_local Δ hΛ (f j) (hfit j)))
  · intro ω
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => by
      rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I,mul_one])

end Sample

open Sample
variable {ι : Type} {l : Filter ι} {ν : Law} {Δ s g v m : ℝ}

theorem eventually_fit {T Λ : ι → ℝ} (h : Tendsto (fun i => T i / Λ i) l atTop)
    {n : ℕ} (f : Fin n → LocalTest Plane.time.side) :
    ∀ᶠ i in l, ∀ j, tsupport (f j).val ⊆ Metric.closedBall 0 (T i / Λ i / 2) := by
  refine eventually_all.mpr fun j => ?_
  obtain ⟨R,hR⟩ := (f j).property.1.isCompact.isBounded.subset_closedBall (0:R3)
  filter_upwards [h.eventually (eventually_ge_atTop (R*2))] with i hi
  exact hR.trans (Metric.closedBall_subset_closedBall (by linarith))

theorem twisted_limit [l.NeBot] [IsProbabilityMeasure ν]
    (hi : IsScaleInvariantField Δ ν)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hs : s ∈ Ioo (1/2:ℝ) 1) (hg : 0 < g)
    (T Λ : ι → ℝ) (w : ι → Twist.Index → ℝ) (μ : ι → Measure Sample)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hT : ∀ i, 0 < T i) (hΛ : ∀ i, 0 < Λ i)
    (hw : ∀ i k, 0 ≤ w i k) (hsum : ∀ i, Summable (w i))
    (hμ : ∀ i, Twisted (μ i) s (T i) (w i))
    (hvol : Tendsto (fun i => T i/Λ i) l atTop)
    (hl : ∀ f : Test, HasCompactSupport f →
      let P := fun i => tilted (μ i) (T i) v g m
      (∀ᶠ i in l, Integrable (fun ω => Real.exp (observe Δ (Λ i) f ω)) (P i)) ∧
      Tendsto (fun i => ∫ ω, Real.exp (observe Δ (Λ i) f ω) ∂P i) l
        (𝓝 (∫ φ, Real.exp (φ f) ∂ν))) :
    ReflectionPositive ν := by
  let P := fun i => tilted (μ i) (T i) v g m
  have hp : ∀ i, IsProbabilityMeasure (P i) := fun i => tilted_prob _ _ _ _ _ hg
  refine reflection_limit (l := l) (Ω := fun _ => Sample) hi he P
    (fun _ => bounce Plane.time) (fun i => observe Δ (Λ i))
    (fun _ => (continuous_bounce _).measurable)
    (fun _ f _ => observe_meas _ _ f) (fun i => obs_line Δ (hΛ i)) hl ?_
  intro n f a
  exact (eventually_fit hvol f).mono fun i hfit =>
    sums_positive hs (hT i) (hw i) (hsum i) (hμ i) hg (hΛ i) f a hfit

end
end ConformalQFT
