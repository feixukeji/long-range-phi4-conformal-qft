import ConformalPhi4.BMSActivity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §3.1. Local domination of the full Fréchet derivatives of a marked integral. -/

open MeasureTheory Filter Topology
namespace ConformalPhi4.BMS
noncomputable section

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {F : α → E → ℂ} {n : ℕ}

/-- The dominating function can depend on the centre of the neighbourhood and on the order. -/
structure DominatedJets (μ : Measure α) (F : α → E → ℂ) (n : ℕ) : Prop where
  smooth : ∀ a, ContDiff ℝ n (F a)
  meas : ∀ j ≤ n, ∀ x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ j (F a) x) μ
  bound : ∀ j ≤ n, ∀ x, ∃ s ∈ 𝓝 x, ∃ b : α → ℝ, Integrable b μ ∧
    ∀ a, ∀ y ∈ s, ‖iteratedFDeriv ℝ j (F a) y‖ ≤ b a

namespace DominatedJets
variable (H : DominatedJets μ F n)
include H

theorem integrable {j : ℕ} (hj : j ≤ n) (x : E) :
    Integrable (fun a => iteratedFDeriv ℝ j (F a) x) μ := by
  obtain ⟨s,hs,b,hb,h⟩ := H.bound j hj x
  exact hb.mono' (H.meas j hj x) (Eventually.of_forall fun a => h a x (mem_of_mem_nhds hs))

theorem hasFDerivAt {j : ℕ} (hj : j < n) (x : E) :
    HasFDerivAt (fun y => ∫ a, iteratedFDeriv ℝ j (F a) y ∂μ)
      (∫ a, fderiv ℝ (iteratedFDeriv ℝ j (F a)) x ∂μ) x := by
  obtain ⟨s,hs,b,hb,h⟩ := H.bound (j+1) hj x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y a => fderiv ℝ (iteratedFDeriv ℝ j (F a)) y)
    hs (Eventually.of_forall (H.meas _ hj.le)) (H.integrable hj.le x) ?_
      (Eventually.of_forall fun a y hy => ?_) hb (Eventually.of_forall fun a y _ => ?_)
  · exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) ℂ).continuous.comp_aestronglyMeasurable
      (H.meas _ hj x)
  · rw [norm_fderiv_iteratedFDeriv]; exact h a y hy
  · exact ((contDiff_nat_iff_continuous_differentiable.mp (H.smooth a)).2 j hj y).hasFDerivAt

theorem interchange {j : ℕ} (hj : j ≤ n) :
    iteratedFDeriv ℝ j (fun y => ∫ a, F a y ∂μ) =
      fun y => ∫ a, iteratedFDeriv ℝ j (F a) y ∂μ := by
  induction j with
  | zero =>
    funext y
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E ℂ).symm.toLinearIsometry.integral_comp_comm (𝕜 := ℝ)
      (μ := μ) (fun a => F a y)).symm
  | succ j ih =>
    funext y
    simp only [iteratedFDeriv_succ_eq_comp_left, ih (Nat.le_of_succ_le hj), Function.comp_apply]
    rw [(H.hasFDerivAt (show j < n from hj) y).fderiv]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) ℂ).symm.toLinearIsometry.integral_comp_comm (𝕜 := ℝ)
      (μ := μ) (fun a => fderiv ℝ (iteratedFDeriv ℝ j (F a)) y)).symm

theorem contDiff : ContDiff ℝ n (fun y => ∫ a, F a y ∂μ) := by
  rw [contDiff_nat_iff_continuous_differentiable]
  constructor
  · intro j hj
    rw [H.interchange hj, continuous_iff_continuousAt]
    intro x
    obtain ⟨s,hs,b,hb,h⟩ := H.bound j hj x
    exact continuousAt_of_dominated (Eventually.of_forall (H.meas j hj))
      (eventually_of_mem hs fun y hy => Eventually.of_forall fun a => h a y hy) hb
      (Eventually.of_forall fun a =>
        ((contDiff_nat_iff_continuous_differentiable.mp (H.smooth a)).1 j hj).continuousAt)
  · intro j hj
    rw [H.interchange hj.le]
    exact fun x => (H.hasFDerivAt hj x).differentiableAt

end DominatedJets
end
end ConformalPhi4.BMS
