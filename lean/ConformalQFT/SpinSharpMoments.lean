import ConformalQFT.SpinSharpRows

/-! Convergence to the finite-volume lattice density, with the same
normalization for the partition function and both moments. -/
namespace ConformalQFT.Lattice.SpinSharp
open MeasureTheory Set Filter Topology Real Griffiths
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I]

lemma test_coord (x : I → ℝ) (i : I) : ‖x i‖ ≤ exp (Q x) := by
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (add_one_le_exp _)
  exact abs_le.mpr ⟨by nlinarith [qcoord x i,sq_nonneg (x i+1)],
    by nlinarith [qcoord x i,sq_nonneg (x i-1)]⟩

private lemma tilt_upper (P : Bonds I) (b r h : ℝ) :
    ∃ C K : ℝ, 0 < K ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x : I → ℝ,
      tilt P b r h t x + 2*Q x ≤ C+K*Q x := by
  let M := ∑ i, ∑ j, |P (i,j)|
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ _ : I, h^2, (1+4*b^4*r^2)*M + 2*b^4*r^2 + 3, by positivity, ?_⟩
  intro t ht x
  have hq : quad P x ≤ M*Q x := by
    unfold quad M
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _)
    · nlinarith [qcoord x i,qcoord x j,sq_nonneg (x i+x j)]
    · nlinarith [qcoord x i,qcoord x j,sq_nonneg (x i-x j)]
  have hs : h * ∑ i, x i ≤ (∑ _ : I, h^2) + Q x := by
    rw [Finset.mul_sum,Q,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (h-x i),sq_nonneg (h+x i)]
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have hh : (1+4*b^4*t^2*r^2)*quad P x ≤ (1+4*b^4*r^2)*(M*Q x) := by
    have hx := qnn x
    refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 1+4*b^4*t^2*r^2)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ 4*b^4*r^2 by positivity)]
  unfold tilt
  linarith only [hs,hh]

variable [DecidableEq I]

lemma tilt_limit {b : ℝ} (hb : 0 < b) (P : Bonds I) (r h : ℝ) {f : (I → ℝ) → ℝ}
    (hf : Continuous f) (hg : ∀ x, ‖f x‖ ≤ exp (2*Q x)) :
    Tendsto (fun n => discrete b n (fun x => exp (tilt P b r h (width b n) x) * f x)) atTop
      (𝓝 (∫ x, exp (-(∑ i, (b*x i)^4/12)) * (exp (tilt P b r h 0 x) * f x))) := by
  obtain ⟨C,K,hK,hc⟩ := tilt_upper P b r h
  refine discrete_limit hb (f := fun t x => exp (tilt P b r h t x) * f x) ?_ (C := C) hK ?_
  · unfold Function.uncurry tilt quad Q
    fun_prop
  · intro t ht x
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (hg x) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    exact hc t ht x

section Lattice
variable {E : Finset Site} {s g b : ℝ}

def latticeMatrix (s g m : ℝ) (E : Finset Site) : Bonds E :=
  fun e => J s e.1 e.2 - if e.1 = e.2 then A s g m else 0

lemma lattice_off (hs : s ∈ Ioo (0:ℝ) 1) (g m : ℝ) (i j : E) (h : i ≠ j) :
    0 ≤ latticeMatrix s g m E (i,j) := by
  simpa only [latticeMatrix,if_neg h,sub_zero] using! (show 0 ≤ J s i j from J_nonneg hs i j)

def shifted (b m r : ℝ) := m - 2*b^4*r^2

private lemma log_weight (hbg : b^4 = 12*g) (s m r h : ℝ) (x : Space E) :
    -(∑ i, (b*x i)^4/12) + tilt (latticeMatrix s g m E) b r h 0 x =
    -(∑ _ : E, B s g (shifted b m r)) + logW s g (shifted b m r) h x := by
  have hq : quad (latticeMatrix s g m E) x =
      ∑ i, ((∑ j, J s i j * x i * x j) - A s g m * (x i)^2) := by
    unfold quad
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [latticeMatrix,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    ring
  rw [tilt,hq,Q,logW]
  simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero,one_mul,
    ← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow,hbg]
  unfold single A shifted
  rw [hbg]
  ring

private lemma raw_limit (hb : 0 < b) (hbg : b^4 = 12*g) (s m r h : ℝ) {f : Space E → ℝ}
    (hf : Continuous f) (hg : ∀ x, ‖f x‖ ≤ exp (2*Q x)) :
    Tendsto (fun n => discrete b n (fun x =>
      exp (tilt (latticeMatrix s g m E) b r h (width b n) x) * f x)) atTop
      (𝓝 (exp (-(∑ _ : E, B s g (shifted b m r))) *
        ∫ x, W s g (shifted b m r) h x * f x)) := by
  have ht := tilt_limit hb (latticeMatrix s g m E) r h hf hg
  have he (x : Space E) : exp (-(∑ i, (b*x i)^4/12)) *
      (exp (tilt (latticeMatrix s g m E) b r h 0 x) * f x) =
      exp (-(∑ _ : E, B s g (shifted b m r))) * (W s g (shifted b m r) h x * f x) := by
    rw [← mul_assoc,← exp_add,log_weight hbg,exp_add,W,mul_assoc]
  simp_rw [he] at ht
  rw [integral_const_mul] at ht
  exact ht

lemma avg_limit (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hb : 0 < b) (hbg : b^4 = 12*g)
    (m r h : ℝ) {f : Space E → ℝ} (hf : Continuous f) (hf' : ∀ x, ‖f x‖ ≤ exp (2*Q x)) :
    Tendsto (fun n => avg (latticeMatrix s g m E) b r h n f) atTop
      (𝓝 ((∫ x, W s g (shifted b m r) h x * f x) / partition s g (shifted b m r) h E)) := by
  have h₁ := raw_limit hb hbg s m r h hf hf'
  have h₂ := raw_limit hb hbg s m r h (E := E) (f := fun _ => 1) continuous_const
    (fun x => by rw [norm_one,one_le_exp_iff]; exact mul_nonneg zero_le_two (qnn x))
  simp only [mul_one] at h₂
  have hpos := partition_pos hs hg (shifted b m r) h E
  have ht := h₁.div h₂ (mul_pos (exp_pos _) hpos).ne'
  rw [mul_div_mul_left _ _ (exp_pos _).ne'] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (avg_ratio _ hb hn r h f).symm

lemma coord_limit (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hb : 0 < b) (hbg : b^4 = 12*g)
    (m r h : ℝ) (i : E) :
    Tendsto (fun n => avg (latticeMatrix s g m E) b r h n (fun x => x i)) atTop
      (𝓝 (∫ σ, σ i.val ∂finiteLaw s g (shifted b m r) h E)) := by
  have he := law_moment s g (shifted b m r) h E (fun _ : Fin 1 => i.val)
  simp [moment,obs,replace,i.property] at he
  rw [he]
  refine avg_limit hs hg hb hbg m r h (continuous_apply i) fun x =>
    (test_coord x i).trans (exp_le_exp.mpr ?_)
  linarith [qnn x]

lemma pair_limit (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hb : 0 < b) (hbg : b^4 = 12*g)
    (m : ℝ) (i j : E) :
    Tendsto (fun n => avg (latticeMatrix s g m E) b 0 0 n (fun x => x i * x j)) atTop
      (𝓝 (∫ σ, σ i.val * σ j.val ∂finiteLaw s g m 0 E)) := by
  have he := law_moment s g m 0 E ![i.val,j.val]
  simp [moment,obs,Fin.prod_univ_two,replace,i.property,j.property] at he
  rw [he]
  have ht := avg_limit hs hg hb hbg m 0 0 (f := fun x : Space E => x i * x j)
    ((continuous_apply i).mul (continuous_apply j))
    (fun x => by
      rw [norm_mul,two_mul,exp_add]
      exact mul_le_mul (test_coord x i) (test_coord x j) (norm_nonneg _) (exp_pos _).le)
  simpa only [shifted,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,sub_zero] using ht

end Lattice
end
end ConformalQFT.Lattice.SpinSharp
