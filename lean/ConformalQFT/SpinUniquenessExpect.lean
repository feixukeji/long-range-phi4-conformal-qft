import ConformalQFT.SpinUniquenessDiagonal
import Mathlib.Algebra.Order.Chebyshev

/-! Normalized two-copy expectations and an integrable cost per site. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology Griffiths SpinCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s g m h C : ℝ} {E : Finset Site} {F G : Field E → ℝ}

abbrev Int (s g m h : ℝ) (F : Field E → ℝ) :=
  WInt (shiftA s g m) (g/4) (rates s h) F

lemma int_one (s : ℝ) (hg : 0 < g) (m h : ℝ) (E : Finset Site) :
    Int s g m h (1 : Field E → ℝ) := WInt.one _ (by positivity) _

lemma norm_add (hf : Int s g m h F) (hj : Int s g m h G) :
    normInt s g m h (fun u => F u + G u) = normInt s g m h F + normInt s g m h G := by
  rw [normInt,hf.eval_add hj,add_div]; rfl

lemma norm_sub (hf : Int s g m h F) (hj : Int s g m h G) :
    normInt s g m h (fun u => F u - G u) = normInt s g m h F - normInt s g m h G := by
  rw [normInt,hf.eval_sub hj,sub_div]; rfl

lemma norm_mul (s g m h : ℝ) (F : Field E → ℝ) (r : ℝ) :
    normInt s g m h (fun u => r * F u) = r * normInt s g m h F := by
  rw [normInt,eval_mul,mul_div_assoc]; rfl

lemma norm_mono (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hf : Int s g m h F)
    (hj : Int s g m h G) (hle : ∀ u, F u ≤ G u) :
    normInt s g m h F ≤ normInt s g m h G :=
  div_le_div_of_nonneg_right (hf.mono hj hle) (normal_pos hs hg m h E).le

lemma norm_sum {ι : Type} [Fintype ι] {f : ι → Field E → ℝ} (hi : ∀ i, Int s g m h (f i)) :
    Int s g m h (fun u => ∑ i, f i u) ∧
    normInt s g m h (fun u => ∑ i, f i u) = ∑ i, normInt s g m h (f i) := by
  unfold Int WInt normInt integralW
  simp only [Finset.mul_sum,integral_finsetSum _ (fun i _ => hi i),Finset.sum_div]
  exact ⟨integrable_finsetSum _ fun i _ => hi i,trivial⟩

lemma left_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) {f : Space E → ℝ}
    (hf : Integrable f (specification s g m h E 0)) :
    Int s g m h (fun u => f (duo u).1) := by
  have := specification_probability hs hg m 0 E 0
  simpa only [mul_one] using wint_product hs hg m h hf (integrable_const 1)

lemma right_int (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (h : ℝ) {f : Space E → ℝ}
    (hf : Integrable f (specification s g m 0 E 0)) :
    Int s g m h (fun u => f (duo u).2) := by
  have := specification_probability hs hg m h E 0
  simpa only [one_mul] using wint_product hs hg m h (integrable_const 1) hf

lemma exp_site (hb : ExpBound (finiteLaw s g m h E) 1 C) (i : E) :
    Integrable (fun t => Real.exp |t i|) (specification s g m h E 0) ∧
      (∫ t, Real.exp |t i| ∂specification s g m h E 0) ≤ C := by
  have hf : Measurable (fun σ : Spin => Real.exp |σ i.val|) := (measurable_pi_apply _).abs.exp
  have he := hb i.val
  simp only [one_mul,finiteLaw] at he
  rw [integrable_map_measure hf.aestronglyMeasurable (replace_measurable E).aemeasurable,
    integral_map (replace_measurable E).aemeasurable hf.aestronglyMeasurable] at he
  simpa only [Function.comp_apply, Function.comp_def,replace,dif_pos i.property] using he

def budget (i : E) (u : Field E) :=
  1000000 * (Real.exp |(duo u).1 i| + Real.exp |(duo u).2 i|)

lemma budget_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (h1 : ExpBound (finiteLaw s g m h E) 1 C) (h0 : ExpBound (finiteLaw s g m 0 E) 1 C)
    (i : E) : Int s g m h (budget i) ∧ normInt s g m h (budget i) ≤ 2000000*C := by
  obtain ⟨hi,hb⟩ := exp_site h1 i
  obtain ⟨hj,hc⟩ := exp_site h0 i
  have hL := left_int hs hg hi
  have hR := right_int hs hg h hj
  refine ⟨(hL.add hR).mul _,?_⟩
  unfold budget
  rw [norm_mul,norm_add hL hR,norm_left hs hg m h (fun t => Real.exp |t i|),
    norm_right hs hg m h (fun t => Real.exp |t i|)]
  linarith

lemma budget_nn (i : E) (u : Field E) : 0 ≤ budget i u := by unfold budget; positivity

lemma pow_exp (x : ℝ) {k : ℕ} (hk : k ≤ 8) : |x| ^ k ≤ 40320 * Real.exp |x| := by
  have h1 := (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp _ (abs_nonneg x) k)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have h := Nat.factorial_le hk
  norm_num [Nat.factorial] at h
  exact_mod_cast h

lemma self_bound (i : E) (u : Field E) (b : Bit) {k : ℕ} (hk : k ≤ 4) :
    |factor (i,some i) 0 b u|^k ≤ budget i u := by
  let x := (duo u).1 i
  let y := (duo u).2 i
  let z := max |x| |y|
  have hz : 0 ≤ z := le_trans (abs_nonneg _) (le_max_left _ _)
  have hx : x^2 ≤ z^2 := sq_le_sq.mpr ((le_max_left _ _).trans (le_abs_self _))
  have hy : y^2 ≤ z^2 := sq_le_sq.mpr ((le_max_right _ _).trans (le_abs_self _))
  have h : |factor (i,some i) 0 b u| ≤ 2*z^2 := by
    rcases bit_cases b with rfl|rfl
    · rw [ordinary]
      change |x*x + y*y| ≤ _
      rw [abs_le]
      constructor <;> nlinarith
    rw [exchange]
    change |x*y + y*x| ≤ _
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x-y)]
  have he : z^(2*k) ≤ 40320 * (Real.exp |x| + Real.exp |y|) := by
    rcases le_total |x| |y| with h|h
    · rw [show z = |y| from max_eq_right h]
      linarith [pow_exp y (show 2*k ≤ 8 by omega),Real.exp_pos |x|]
    · rw [show z = |x| from max_eq_left h]
      linarith [pow_exp x (show 2*k ≤ 8 by omega),Real.exp_pos |y|]
  refine (pow_le_pow_left₀ (abs_nonneg _) h k).trans ?_
  rw [mul_pow,← pow_mul]
  have h2 : (2:ℝ)^k ≤ 16 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans_eq (by norm_num)
  change _ ≤ 1000000 * (Real.exp |x| + Real.exp |y|)
  linarith only [he,mul_le_mul_of_nonneg_right h2 (pow_nonneg hz (2*k)),Real.exp_pos |x|,Real.exp_pos |y|]

lemma pair_bound (i j : E) (u : Field E) :
    factor (i,some j) 0 0 u ≤ budget i u + budget j u := by
  have hi := self_bound i u 0 (by norm_num : 1 ≤ 4)
  have hj := self_bound j u 0 (by norm_num : 1 ≤ 4)
  rw [pow_one,ordinary] at hi hj
  rw [ordinary]
  linarith only [sq_nonneg (spin u i 0-spin u j 0),sq_nonneg (spin u i 1-spin u j 1),
    (le_abs_self _).trans hi, (le_abs_self _).trans hj,budget_nn i u,budget_nn j u]

lemma external_bound (i : E) (u : Field E) : spin u i 0 ≤ budget i u := by
  have ht := (le_abs_self ((duo u).1 i)).trans (show |(duo u).1 i| ≤ Real.exp |(duo u).1 i|
    from (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  change (duo u).1 i ≤ _
  unfold budget
  linarith only [ht,Real.exp_pos |(duo u).1 i|,Real.exp_pos |(duo u).2 i|]

end
end ConformalQFT.Lattice.Uniqueness.Tangle
