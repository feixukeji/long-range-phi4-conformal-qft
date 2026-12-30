import ConformalQFT.BridgeLawPositive
import Mathlib.Analysis.InnerProductSpace.Completion

/-! Hilbert realization of the positive image sum. Formal vectors with
zero squared norm are identified in the separated completion. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5800

variable {K ε r : ℝ} {L : ℕ} {d : CovarianceData K 6 L ε}

@[instance_reducible]
private def form (M : FluctuationLaw d) (hr : 0 < r) :
    PreInnerProductSpace.Core ℝ (E3 →₀ ℝ) where
  inner a b := a.sum fun x t => b.sum fun y u => t*u*summed d r (x-y)
  conj_inner_symm a b := by
    simp only [starRingEnd_apply,star_trivial]
    rw [Finsupp.sum_comm]
    refine Finsupp.sum_congr fun x _ => Finsupp.sum_congr fun y _ => ?_
    rw [summed_symm M hr,mul_comm (b y)]
  re_inner_nonneg a := summed_positive M hr a.support a
  add_left a b c := by
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add,add_mul]
  smul_left a b z := by
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,mul_assoc]

theorem realize_sum (M : FluctuationLaw d) (hr : 0 < r) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (k : E3 → H), Dense (Submodule.span ℝ (range k) : Set H) ∧
        ∀ x y, ⟪k x,k y⟫_ℝ = summed d r (x-y) := by
  let core := form M hr
  let _ : SeminormedAddCommGroup (E3 →₀ ℝ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ (E3 →₀ ℝ) := .ofCore core
  let H := UniformSpace.Completion (E3 →₀ ℝ)
  let k : E3 → H := fun x => (Finsupp.single x (1:ℝ) : E3 →₀ ℝ)
  refine ⟨H,inferInstance,inferInstance,inferInstance,k,?_,fun x y => ?_⟩
  · refine Dense.mono ?_ (UniformSpace.Completion.denseRange_coe (α := E3 →₀ ℝ))
    rintro _ ⟨a,rfl⟩
    induction a using Finsupp.induction with
    | zero => exact Submodule.zero_mem _
    | single_add x t a _ _ ih =>
      rw [UniformSpace.Completion.coe_add,← Finsupp.smul_single_one,UniformSpace.Completion.coe_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self x))) ih
  unfold k
  rw [UniformSpace.Completion.inner_coe]
  change (Finsupp.single x (1:ℝ)).sum (fun i t =>
    (Finsupp.single y (1:ℝ)).sum fun j u => t*u*summed d r (i-j)) = _
  simp [Finsupp.sum_single_index]

end
end ConformalQFT.Lattice.Bridge
