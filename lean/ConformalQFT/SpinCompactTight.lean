import ConformalQFT.SpinCompactMoment
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Ultrafilter

/-! Tightness on the full countable product and weak limits along finer filters. -/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace ConformalQFT.Lattice.SpinCompact
noncomputable section

private lemma tail {P : State} [IsProbabilityMeasure P] {C : ℝ} (hC : 0 < C)
    (h : ExpBound P 1 C) (x : Site) {δ : ℝ≥0} (hδ : 0 < δ) :
    P {σ | C / δ < |σ x|} ≤ δ := by
  have hδ' : 0 < (δ:ℝ) := hδ
  let R := C / (δ:ℝ)
  have hR : 0 < R := div_pos hC hδ'
  let F (σ : Spin) := Real.exp (1 * |σ x|)
  have htail := mul_meas_ge_le_integral_of_nonneg
    (f := F) (ae_of_all _ fun _ => (Real.exp_pos _).le) (h x).1 R
  have hsub : {σ : Spin | C / δ < |σ x|} ⊆ {σ | R ≤ F σ} := by
    intro σ hσ
    change R < |σ x| at hσ
    change R ≤ Real.exp (1 * |σ x|)
    rw [one_mul]
    exact le_trans (by linarith : R ≤ |σ x| + 1) (Real.add_one_le_exp _)
  have hb : P.real {σ | R ≤ F σ} ≤ (δ:ℝ) := by
    apply le_of_mul_le_mul_left _ hR
    rw [show R * (δ:ℝ) = C from div_mul_cancel₀ _ hδ'.ne']
    exact htail.trans (h x).2
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (μ := P)]
  exact (ENNReal.ofReal_le_ofReal hb).trans_eq ENNReal.ofReal_coe_nnreal

/-- The countable product of coordinate intervals is compact, while the sum
of the individual tail budgets can be made arbitrarily small. -/
theorem compact_family {C : ℝ} (hC : 0 < C) :
    IsCompact (closure {P : ProbabilityMeasure Spin | ExpBound (P : State) 1 C}) := by
  refine isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_)
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' Site
  let A (x : Site) := Icc (-(C / (δ x : ℝ))) (C / (δ x : ℝ))
  let K : Set Spin := {σ | ∀ x, σ x ∈ A x}
  have hk : IsCompact K := isCompact_pi_infinite (s := A) fun _ => isCompact_Icc
  refine ⟨K, hk, ?_⟩
  rintro _ ⟨P,hP,rfl⟩
  let B (x : Site) := {σ : Spin | C / (δ x : ℝ) < |σ x|}
  have hsub : Kᶜ ⊆ ⋃ x, B x := by
    intro σ hσ
    by_contra hn
    exact hσ fun x => abs_le.mp (le_of_not_gt fun hx => hn (mem_iUnion.mpr ⟨x, hx⟩))
  refine (measure_mono hsub).trans ((measure_iUnion_le B).trans (le_trans ?_ hs.le))
  exact ENNReal.tsum_le_tsum fun x => tail hC hP x (hδ x)

variable {ι : Type} {l : Filter ι} {μ : ι → State}

/-- Terms before the eventual probability hypothesis takes effect do not enter
the compactness or moment arguments. -/
def prob (μ : ι → State) (i : ι) : ProbabilityMeasure Spin := by
  classical
  exact if hp : IsProbabilityMeasure (μ i) then ⟨μ i,hp⟩
    else ⟨Measure.dirac (0:Spin),inferInstance⟩

lemma prob_eq (hp : ∀ᶠ i in l, IsProbabilityMeasure (μ i)) :
    ∀ᶠ i in l, (prob μ i : State) = μ i := by
  filter_upwards [hp] with i hi
  unfold prob
  erw [dif_pos hi]
  rfl

lemma state_limit (hp : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    {P : ProbabilityMeasure Spin} (h : Tendsto (prob μ) l (𝓝 P)) :
    StateLimit μ l (P : State) := by
  refine ⟨P.property, fun f => ?_⟩
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) f).congr' ?_
  filter_upwards [prob_eq hp] with i hi
  rw [hi]

end
end ConformalQFT.Lattice.SpinCompact
