import ConformalQFT.Kinetic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Sign averaging for finite-volume correlation inequalities. At a fixed
configuration the signs form a finite group. We test a function on this group
against all real characters, translated to a chosen positive configuration. -/

namespace ConformalQFT.Lattice.Griffiths

open MeasureTheory

noncomputable section

variable {G : Type} [CommGroup G] [Fintype G] {a : G} {f g : G → ℝ}

def Tests (a : G) (u : G → ℝ) : Prop :=
  ∀ χ : G →* ℝ, 0 ≤ ∑ e, χ (a * e) * u e

/-- Multiplication by `f` preserves nonnegativity of all character sums. -/
def Good (a : G) (f : G → ℝ) : Prop :=
  ∀ u, Tests a u → Tests a (fun e => f e * u e)

private lemma tests_one (a : G) : Tests a (fun _ => 1) := by
  intro χ
  simp only [mul_one]
  rw [show (∑ e, χ (a * e)) = ∑ e, χ e from Equiv.sum_comp (Equiv.mulLeft a) χ]
  by_cases h : ∀ e, χ e = 1
  · exact Finset.sum_nonneg fun e _ => (h e).symm ▸ zero_le_one
  push Not at h
  obtain ⟨x, hx⟩ := h
  have he : χ x * (∑ e, χ e) = ∑ e, χ e := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft x) χ
  have hz : (χ x - 1) * (∑ e, χ e) = 0 := by rw [sub_mul, he, one_mul, sub_self]
  exact le_of_eq ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hx)).symm

lemma Good.sum_nonneg (hf : Good a f) : 0 ≤ ∑ e, f e := by
  simpa using hf _ (tests_one a) 1

lemma Good.const {c : ℝ} (hc : 0 ≤ c) : Good a (fun _ => c) := by
  intro u hu χ
  simp only [mul_left_comm _ c, ← Finset.mul_sum]
  exact mul_nonneg hc (hu χ)

lemma Good.add (hf : Good a f) (hg : Good a g) : Good a (fun e => f e + g e) := by
  intro u hu χ
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  exact add_nonneg (hf u hu χ) (hg u hu χ)

lemma Good.mul (hf : Good a f) (hg : Good a g) : Good a (fun e => f e * g e) := by
  intro u hu
  simp only [mul_assoc]
  exact hf _ (hg _ hu)

lemma Good.pow (hf : Good a f) (n : ℕ) : Good a (fun e => f e ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Good.const (a := a) zero_le_one)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma Good.exp (hf : Good a f) : Good a (fun e => Real.exp (f e)) := by
  intro u hu χ
  have h : HasSum (fun n : ℕ => ∑ e, χ (a * e) * ((f e ^ n / ↑n.factorial) * u e))
      (∑ e, χ (a * e) * (Real.exp (f e) * u e)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact hasSum_sum fun e _ =>
      ((NormedSpace.expSeries_div_hasSum_exp (f e)).mul_right _).mul_left _
  rw [← h.tsum_eq]
  refine tsum_nonneg fun n => ?_
  simp only [div_eq_mul_inv]
  exact ((hf.pow n).mul (Good.const (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹))) u hu χ

lemma Good.sum {ι : Type} (s : Finset ι) (F : ι → G → ℝ) (h : ∀ i, Good a (F i)) :
    Good a (fun e => ∑ i ∈ s, F i e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Good.const le_rfl
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma Good.prod {ι : Type} (s : Finset ι) (F : ι → G → ℝ) (h : ∀ i, Good a (F i)) :
    Good a (fun e => ∏ i ∈ s, F i e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Good.const zero_le_one
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

lemma Good.exp_sum {ι : Type} (s : Finset ι) (F : ι → G → ℝ)
    (h : ∀ i, Good a (fun e => Real.exp (F i e))) :
    Good a (fun e => Real.exp (∑ i ∈ s, F i e)) := by
  simp only [Real.exp_sum]
  exact Good.prod s (fun i e => Real.exp (F i e)) h

lemma Good.congr (hf : Good a f) (he : ∀ e, f e = g e) : Good a g :=
  (funext he : f = g) ▸ hf

lemma good_character (χ : G →* ℝ) (t : ℝ) (hsq : χ a * χ a = 1) (hp : 0 ≤ χ a * t) :
    Good a (fun e => χ e * t) := by
  intro u hu ψ
  have h := mul_nonneg hp (hu (ψ * χ))
  rw [Finset.mul_sum] at h
  refine h.trans_eq (Finset.sum_congr rfl fun e _ => ?_)
  simp only [MonoidHom.mul_apply, map_mul]
  linear_combination (t * ψ a * ψ e * χ e * u e) * hsq

/-- The sum and difference of products are built recursively using only
products, sums, and the positive scalar `1/2`. -/
lemma good_pair_products {ι : Type} (s : Finset ι) (F H : ι → G → ℝ)
    (hp : ∀ i, Good a (fun e => F i e + H i e)) (hm : ∀ i, Good a (fun e => F i e - H i e)) :
    Good a (fun e => (∏ i ∈ s, F i e) + ∏ i ∈ s, H i e) ∧
    Good a (fun e => (∏ i ∈ s, F i e) - ∏ i ∈ s, H i e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨Good.const (by norm_num), Good.const (by norm_num)⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have half := Good.const (a := a) (by norm_num : (0:ℝ) ≤ 1/2)
    constructor
    · exact (half.mul (((hp i).mul ih.1).add ((hm i).mul ih.2))).congr fun e => by ring
    · exact (half.mul (((hp i).mul ih.2).add ((hm i).mul ih.1))).congr fun e => by ring

section Averaging

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

private lemma preserves (R : V →ₗ[ℝ] V) (hR : Function.Involutive R) :
    MeasurePreserving R μ μ := by
  have h : R.comp R = LinearMap.id := LinearMap.ext hR
  have hd : LinearMap.det R ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, h, LinearMap.det_id]
  refine ⟨R.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ (by
    intro hz; simp [hz] at hd : LinearMap.det R ≠ 0)]
  rcases sq_eq_one_iff.mp hd with he | he <;> simp [he]

lemma integral_of_signs (R : G → V →ₗ[ℝ] V) (hR : ∀ e, Function.Involutive (R e))
    {F : V → ℝ} (hF : Integrable F μ) (hp : ∀ t, ∃ a, Good a (fun e => F (R e t))) :
    0 ≤ ∫ t, F t ∂μ := by
  have hm (e : G) : MeasurePreserving (R e) μ μ := preserves _ (hR e)
  have he (e : G) : MeasurableEmbedding (R e) :=
    (show V ≃ᵐ V from ⟨(hR e).toPerm _, (hm e).measurable, (hm e).measurable⟩).measurableEmbedding
  have hi (e : G) : Integrable (fun t => F (R e t)) μ :=
    ((hm e).integrable_comp_emb (he e)).mpr hF
  have h : 0 ≤ ∫ t, ∑ e, F (R e t) ∂μ := integral_nonneg fun t => (hp t).choose_spec.sum_nonneg
  rw [integral_finsetSum _ (fun e _ => hi e)] at h
  simp_rw [fun e => (hm e).integral_comp (he e) F] at h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

end Averaging
end
end ConformalQFT.Lattice.Griffiths
