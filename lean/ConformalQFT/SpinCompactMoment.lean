import ConformalQFT.LatticeDefinitions
import ConformalQFT.SpinBoundLimit

/-! Bounds and convergence of arbitrary spin monomials, with repeated sites
allowed. Only a single exponential bound is needed for the polynomial estimates. -/

open MeasureTheory Set Filter Topology
namespace ConformalQFT.Lattice.SpinCompact
noncomputable section

def ExpBound (P : State) (b C : ℝ) : Prop :=
  ∀ x : Site, Integrable (fun σ => Real.exp (b * |σ x|)) P ∧
    (∫ σ, Real.exp (b * |σ x|) ∂P) ≤ C

def monomial {n : ℕ} (x : Fin n → Site) (σ : Spin) := ∏ j, σ (x j)

lemma monomial_continuous {n : ℕ} (x : Fin n → Site) : Continuous (monomial x) :=
  continuous_finsetProd _ fun i _ => continuous_apply (x i)

private lemma square_le {n : ℕ} (x : Fin n → Site) (σ : Spin) :
    monomial x σ ^ 2 ≤ ((2*n).factorial : ℝ) *
      (1 + ∑ i, Real.exp (1 * |σ (x i)|)) := by
  by_cases hn : n = 0
  · subst n; simp [monomial]
  obtain ⟨i,hi,hmax⟩ := Finset.univ.exists_max_image (fun j => |σ (x j)|)
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  have h : |monomial x σ| ≤ |σ (x i)| ^ n := by
    unfold monomial
    rw [Finset.abs_prod]
    simpa using Finset.prod_le_prod (fun j _ => abs_nonneg (σ (x j))) hmax
  have hf : (0 : ℝ) < (2*n).factorial := by exact_mod_cast Nat.factorial_pos _
  have hp := Real.pow_div_factorial_le_exp |σ (x i)| (abs_nonneg _) (2*n)
  rw [div_le_iff₀ hf, mul_comm (Real.exp _)] at hp
  have he : Real.exp |σ (x i)| ≤ ∑ j, Real.exp (1 * |σ (x j)|) := by
    simpa only [one_mul] using Finset.single_le_sum (f := fun j => Real.exp |σ (x j)|)
      (fun j _ => (Real.exp_pos _).le) hi
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  rw [← pow_mul, Nat.mul_comm n 2]
  exact hp.trans (mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_left zero_le_one)) hf.le)

theorem monomial_bound {P : State} [IsProbabilityMeasure P] {C : ℝ} (h : ExpBound P 1 C)
    {n : ℕ} (x : Fin n → Site) :
    SecondBound (monomial x) (((2*n).factorial : ℝ) * (1 + n*C)) P := by
  let G (i : Fin n) (σ : Spin) := Real.exp (1 * |σ (x i)|)
  have hi (i : Fin n) : Integrable (G i) P := (h (x i)).1
  have hs : Integrable (fun σ => ∑ i, G i σ) P := integrable_finsetSum _ fun i _ => hi i
  have hb : Integrable (fun σ => ((2*n).factorial : ℝ) * (1 + ∑ i, G i σ)) P :=
    ((integrable_const _).add hs).const_mul _
  refine ⟨inferInstance, hb.mono' ((monomial_continuous x).pow 2).aestronglyMeasurable
    (ae_of_all _ fun σ => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact square_le x σ
  refine (integral_mono_of_nonneg (ae_of_all _ fun σ => sq_nonneg (monomial x σ))
    hb (ae_of_all _ (square_le x))).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) hs,
    integral_finsetSum _ (fun i _ => hi i), integral_const, probReal_univ, one_smul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add_right
  simpa [G] using Finset.sum_le_sum (s := Finset.univ) fun i _ => (h (x i)).2

lemma monomial_integrable {P : State} [IsProbabilityMeasure P]
    (h : ∀ x : Site, Integrable (fun σ => Real.exp (1 * |σ x|)) P)
    {n : ℕ} (x : Fin n → Site) : Integrable (monomial x) P := by
  have hi : Integrable (fun σ => ∑ i, Real.exp (1 * |σ (x i)|)) P :=
    integrable_finsetSum _ fun i _ => h (x i)
  have hb : Integrable (fun σ => ((2*n).factorial : ℝ) *
      (1 + ∑ i, Real.exp (1 * |σ (x i)|))) P := ((integrable_const _).add hi).const_mul _
  have hs : Integrable (fun σ => monomial x σ ^ 2) P :=
    hb.mono' ((monomial_continuous x).pow 2).aestronglyMeasurable (ae_of_all _ fun σ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact square_le x σ)
  exact (memLp_two_iff_integrable_sq (monomial_continuous x).aestronglyMeasurable).mpr hs
    |>.integrable (by norm_num)

variable {ι : Type} {l : Filter ι} [l.NeBot] {μ : ι → State} {P : State}

lemma limit_exp (hw : StateLimit μ l P) (hp : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    {b C : ℝ} (he : ∀ᶠ i in l, ExpBound (μ i) b C) : ExpBound P b C := by
  intro x
  let F (σ : Spin) := Real.exp (b * |σ x| / 2)
  have hc : Continuous F := by unfold F; fun_prop
  have heq (σ : Spin) : F σ ^ 2 = Real.exp (b * |σ x|) := by
    unfold F
    rw [sq, ← Real.exp_add, add_halves]
  have hb : ∀ᶠ i in l, SecondBound F C (μ i) := by
    filter_upwards [hp,he] with i hi hi'
    exact ⟨hi, by simpa only [heq] using (hi' x).1, by simpa only [heq] using (hi' x).2⟩
  simpa only [heq] using (SecondBound.of_limit hw hc hb).2

lemma limit_monomial (hw : StateLimit μ l P) (hp : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    {C : ℝ} (he : ∀ᶠ i in l, ExpBound (μ i) 1 C) {n : ℕ} (x : Fin n → Site) :
    Integrable (monomial x) P ∧
    Tendsto (fun i => ∫ σ, monomial x σ ∂μ i) l (𝓝 (∫ σ, monomial x σ ∂P)) := by
  have hb : ∀ᶠ i in l, SecondBound (monomial x) (((2*n).factorial : ℝ) * (1 + n*C)) (μ i) := by
    filter_upwards [hp,he] with i hi hi'
    exact monomial_bound hi' x
  exact ⟨(SecondBound.of_limit hw (monomial_continuous x) hb).integrable (monomial_continuous x),
    SecondBound.tendsto hw (monomial_continuous x) hb⟩

end
end ConformalQFT.Lattice.SpinCompact
