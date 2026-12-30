import ConformalQFT.SpinUniquenessDuo

/-! Absolute convergence of the current expansion with an arbitrary
finite list of marked bonds. The estimate uses a product Gaussian
majorant; its constant may depend on the finite volume. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1400000
variable {V Y : Type} [Fintype V] [Fintype Y]

def total (u : Field V) := ∑ v, radiusSq (u v)

lemma weight_pos (a : V → ℝ) (g : ℝ) (u : Field V) : 0 < weight a g u :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

lemma weight_cont (a : V → ℝ) (g : ℝ) : Continuous (weight a g) :=
  continuous_finsetProd _ fun v _ => (density_cont _ _).comp (continuous_apply v)

lemma interaction_cont (κ : Bond V → ℝ) : Continuous (interaction κ) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (factor_cont _ _ _)

lemma total_nn (u : Field V) : 0 ≤ total u := Finset.sum_nonneg fun _ _ => radiusSq_nn _

lemma total_coord (u : Field V) (v : V) (i : Bit) : (u v i)^2 ≤ total u := by
  have he : u v i ^ 2 ≤ radiusSq (u v) := by
    rcases bit_cases i with rfl|rfl <;> unfold radiusSq <;> nlinarith
  exact he.trans (Finset.single_le_sum (f := fun w => radiusSq (u w))
    (fun _ _ => radiusSq_nn _) (Finset.mem_univ _))

lemma factor_bound (u : Field V) (e : Bond V) (b d : Bit) :
    |factor e b d u| ≤ 2 * (1 + total u) := by
  have ht := total_nn u
  have h (i j : Bit) : |u e.1 i * component u e.2 j| ≤ 1 + total u := by
    have h1 := total_coord u e.1 i
    have h2 : component u e.2 j ^ 2 ≤ 1 + total u := by
      cases e.2 with
      | none => simp [component,ht]
      | some v => exact (total_coord u v j).trans (le_add_of_nonneg_left zero_le_one)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u e.1 i + component u e.2 j)],
      by nlinarith [sq_nonneg (u e.1 i - component u e.2 j)]⟩
  rw [factor_eq,two_mul]
  refine (abs_add_le _ _).trans (add_le_add (h _ _) ?_)
  rw [abs_mul,show |sign d| = 1 by rcases bit_cases d with rfl|rfl <;> simp,one_mul]
  exact h _ _

def observable (e : Y → Bond V) (b d : Y → Bit) (u : Field V) :=
  ∏ i, factor (e i) (b i) (d i) u

omit [Fintype V] in
lemma obs_cont (e : Y → Bond V) (b d : Y → Bit) : Continuous (observable e b d) :=
  continuous_finsetProd _ fun _ _ => factor_cont _ _ _

lemma obs_bound (e : Y → Bond V) (b d : Y → Bit) (u : Field V) :
    |observable e b d u| ≤ Real.exp (Fintype.card Y * (2 * (1 + total u))) := by
  rw [observable,Finset.abs_prod,Real.exp_nat_mul,
    ← Finset.card_univ (α := Y),← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun _ _ => ?_
  exact (factor_bound _ _ _ _).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))

lemma total_int (a : V → ℝ) {g : ℝ} (hg : 0 < g) (C : ℝ) :
    Integrable (fun u : Field V => weight a g u * Real.exp (C * (1 + total u))) := by
  obtain ⟨n,hn⟩ := exists_nat_gt C
  have hi : Integrable (fun u : Field V => ∏ v, Real.exp (-radiusSq (u v))) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ v => Real.exp (-radiusSq v))
      fun _ => gaussian_integrable
  let K (v : V) := Real.exp (((n:ℝ)+1-2*a v)^2 / (8*g))
  have hc : Continuous (total (V := V)) := by unfold total radiusSq; fun_prop
  refine (hi.const_mul (Real.exp C * ∏ v, K v)).mono'
    ((weight_cont a g).mul (continuous_const.mul (continuous_const.add hc)).rexp).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (mul_pos (weight_pos _ _ _) (Real.exp_pos _)).le,
    mul_add,mul_one,Real.exp_add,mul_left_comm,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn.le (total_nn u)))
    (weight_pos _ _ _).le) ?_) (Real.exp_pos _).le
  unfold weight total
  rw [Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    fun v _ => density_bound _ hg _ _

lemma absolute_int (a : V → ℝ) {g : ℝ} (hg : 0 < g) (κ : Bond V → ℝ)
    (e : Y → Bond V) (b d : Y → Bit) :
    Integrable (fun u => weight a g u * |observable e b d u| * Real.exp |interaction κ u|) := by
  let C := (Fintype.card Y : ℝ) + ∑ z, |κ z|
  have hc := ((weight_cont a g).mul (obs_cont e b d).abs).mul (interaction_cont κ).abs.rexp
  refine (total_int a hg (C*2)).mono' hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have hh : |interaction κ u| ≤ (∑ z, |κ z|) * (2 * (1 + total u)) := by
    rw [interaction,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (factor_bound _ _ _ _) (abs_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (weight_pos _ _ _).le (abs_nonneg _))
    (Real.exp_pos _).le),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos _ _ _).le
  unfold C
  rw [mul_assoc _ 2,add_mul,Real.exp_add]
  exact mul_le_mul (obs_bound e b d u) (Real.exp_le_exp.mpr hh) (Real.exp_pos _).le
    (Real.exp_pos _).le

def coeff (κ : Bond V → ℝ) {n : ℕ} (x : Fin n → Bond V) :=
  (∏ i, κ (x i)) / n.factorial

def sumTerm (a : V → ℝ) (g : ℝ) (κ : Bond V → ℝ) (e : Y → Bond V) (b d : Y → Bit)
    (n : ℕ) := ∑ x : Fin n → Bond V, coeff κ x *
      ∫ u, weight a g u * (observable e b d u * observable x 0 0 u)

omit [Fintype V] in
lemma coeff_nn {κ : Bond V → ℝ} (hk : 0 ≤ κ) {n : ℕ} (x : Fin n → Bond V) :
    0 ≤ coeff κ x := div_nonneg (Finset.prod_nonneg fun _ _ => hk _) (by positivity)

variable [DecidableEq V] [DecidableEq Y]

lemma term_eq (a : V → ℝ) {g : ℝ} (hg : 0 < g) (κ : Bond V → ℝ)
    (e : Y → Bond V) (b d : Y → Bit) (n : ℕ) :
    sumTerm a g κ e b d n =
      ∫ u, weight a g u * observable e b d u * (interaction κ u ^ n / n.factorial) := by
  let F (x : Fin n → Bond V) (u : Field V) :=
    weight a g u * (observable e b d u * observable x 0 0 u)
  have hi (x : Fin n → Bond V) : Integrable (F x) := by
    have ht := (fixed_integral a hg (Sum.elim e x) (Sum.elim b 0) (Sum.elim d 0)).1
    simpa only [Fintype.prod_sum_type, Sum.elim_inl,Sum.elim_inr,F,observable] using ht
  have he (u : Field V) : weight a g u * observable e b d u * (interaction κ u ^ n / n.factorial) =
      ∑ x : Fin n → Bond V, coeff κ x * F x u := by
    rw [interaction,Fintype.sum_pow,Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold F coeff observable
    simp only [Pi.zero_apply,Finset.prod_mul_distrib]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ fun x _ => (hi x).const_mul (coeff κ x)]
  simp only [integral_const_mul]
  rfl

theorem current_series (a : V → ℝ) {g : ℝ} (hg : 0 < g) (κ : Bond V → ℝ)
    (e : Y → Bond V) (b d : Y → Bit) :
    HasSum (sumTerm a g κ e b d) (∫ u, fullWeight a g κ u * observable e b d u) := by
  let F (u : Field V) := weight a g u * observable e b d u
  let G := interaction κ
  have hs (t : ℝ) : HasSum (fun n : ℕ => t ^ n / n.factorial) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hc : Continuous F := (weight_cont _ _).mul (obs_cont _ _ _)
  have hG : Continuous G := interaction_cont _
  rw [funext (term_eq a hg κ e b d)]
  refine hasSum_integral_of_dominated_convergence
    (fun n u => |F u| * (|G u|^n / n.factorial))
    (fun n => (hc.mul ((hG.pow n).div_const _)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ((hs _).mul_left _).summable)
    ?_ (ae_of_all _ fun u => ?_)
  · simp [F,G,abs_mul]
  · have he (u : Field V) : (∑' n : ℕ, |F u| * (|G u|^n / n.factorial)) =
        weight a g u * |observable e b d u| * Real.exp |interaction κ u| := by
      rw [((hs |G u|).mul_left |F u|).tsum_eq]
      simp only [F,G,abs_mul,abs_of_pos (weight_pos _ _ _)]
    simp_rw [he]
    exact absolute_int _ hg _ _ _ _
  · rw [fullWeight,mul_right_comm]
    exact (hs _).mul_left _

end
end ConformalQFT.Lattice.Uniqueness.Tangle
