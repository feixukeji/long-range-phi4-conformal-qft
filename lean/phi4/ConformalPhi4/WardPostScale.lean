import ConformalPhi4.WardNoiseExtract

/-! Switching off extraction at a fixed integrated activity. This
also works when several marked increments are already present. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Extraction Classical
set_option maxHeartbeats 1500000
variable {σ L : ℕ} {hσ : 2 ≤ σ} {ho : Odd L} {y : Blk} {X Z : Finset Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η δ : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w J : ∀ X, Activity σ hσ X}

def scaledPost (L : ℕ) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (J : ∀ X, Activity σ hσ X) (τ : ℂ) : RemainderData σ hσ :=
  extractionFor L e D u.g u.m J
    (fun W l => τ * stepF₀ L e D μ u W l)
    (fun W l x => τ * stepF₁ L e D μ u W l x)

set_option maxHeartbeats 1000000 in
theorem post_entire (hL : Odd L) (ht : ∀ l ∈ Z, TraceBound σ hσ {l}) (hz : IsPoly L 1 Z) (J : ∀ X, Activity σ hσ X) :
    EntireJet 9 (fun τ => scaledPost L e D.cov M.P u J τ Z) := by
  let V := Field σ hσ Z
  let v := fun l (φ : V) => if hl : l ∈ Z then Complex.exp
    (-coarsePotential L e D.cov u.g u.m (restrictField (singleton_subset_iff.mpr hl) φ)) else 1
  let k := fun X (_τ : ℂ) (φ : V) => readSub J X φ
  let f := fun W l (τ : ℂ) (φ : V) => if hl : l ∈ Z then
    τ * stepF₀ L e D.cov M.P u W l + τ * stepF₁ L e D.cov M.P u W l
      (restrictField (singleton_subset_iff.mpr hl) φ) else 0
  have hv (l) : Regular (v l) := by
    unfold v
    by_cases hl : l ∈ Z
    · simp only [dif_pos hl,coarsePotential]
      exact (((ht l hl).potential_regular MeasurableSet.univ _ _ _).restrict _).neg.exp
    · simp only [dif_neg hl]; exact Regular.const _
  have hk (X) : EntireJet 9 (k X) := (readSub_regular J X Z).fixed
  have hf (W l) : EntireJet 9 (f W l) := by
    unfold f
    by_cases hl : l ∈ Z
    · simp only [dif_pos hl]
      have hr : Regular (stepF₁ L e D.cov M.P u W l) := (ht l hl).extract_regular D hL _ _ _
      exact (EntireJet.scalar (differentiable_id.mul (differentiable_const _))).add
        ((EntireJet.scalar differentiable_id).mul ((hr.restrict _).fixed))
    · simp only [dif_neg hl]; exact EntireJet.fixed contDiff_const
  have hn (W l) : EntireJet 9 (fun τ φ => -f W l τ φ) := by
    simpa only [zero_sub] using (EntireJet.fixed (contDiff_const (c := (0:ℂ)))).sub (hf W l)
  have hE : Differentiable ℂ (fun τ : ℂ => (∏ l ∈ Z, Complex.exp
      (∑ W ∈ sm L l, τ * stepF₀ L e D.cov M.P u W l))⁻¹) := by
    simp only [← Complex.exp_sum,← Complex.exp_neg]
    fun_prop
  unfold scaledPost extractionFor
  simp only [if_pos hz,extractStep,extr,Extraction.act]
  refine (EntireJet.scalar hE).mul (EntireJet.sum _ fun C _ => ?_)
  unfold Extraction.term
  by_cases ho : Valid (Tch L) C
  · simp only [if_pos ho,Kt,Jp,Extraction.act]
    refine ((EntireJet.prod _ fun l _ => (hv l).fixed.mul
      (EntireJet.prod _ fun W _ => (hf W l).exp)).mul (EntireJet.prod _ fun Y _ => ?_)).mul
      (EntireJet.prod _ fun W _ => (EntireJet.prod _ fun l _ => (hn W l).exp).sub
        (EntireJet.fixed contDiff_const))
    exact (hk Y).sub ((EntireJet.prod _ fun l _ => (hv l).fixed).mul
      (EntireJet.sum _ fun S _ => EntireJet.prod _ fun W _ =>
        (EntireJet.prod _ fun l _ => (hf W l).exp).sub (EntireJet.fixed contDiff_const)))
  · simp only [if_neg ho]; exact EntireJet.fixed contDiff_const

lemma post_one : scaledPost L e D.cov M.P u J 1 =
    post L e D.cov M.P u (fun X => J X) := by
  simp only [scaledPost,one_mul]; rfl

lemma post_zero (hJ : SupportedOnPolymers L 1 (fun X => J X)) :
    scaledPost L e D.cov M.P u J 0 = fun X => (J X).toFun := by
  funext X φ
  simp only [scaledPost,zero_mul]
  by_cases hx : IsPoly L 1 X
  · exact extractionFor_zero _ _ _ _ _ hx φ
  exact (extractionFor_supported _ _ _ _ _ _ _ _ X hx φ).trans (hJ X hx φ).symm

end
end ConformalPhi4.BMS.Joint
