/-
`n` 阶射流的范数（引理 14.2(b) 用）：`Jn n g t = ∑_{m ≤ n} ‖g^{(m)}(t)‖ / m!`。

它是附录 B 的 `‖·‖_h`（`n₀ = n`）沿同一方向的部分，次可乘；与多线性的定义只差常数 `n^n / n!`。
-/
import ConformalPhi4.ParamInt
import ConformalPhi4.ClusterBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

open Finset Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace JetN

/-- `n` 阶射流的范数。 -/
noncomputable def Jn (n : ℕ) (g : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∑ m ∈ range (n + 1), ‖iteratedDeriv m g t‖ / (m.factorial : ℝ)

variable {n : ℕ} {f g : ℝ → ℂ} {t : ℝ}

lemma Jn_nonneg (n : ℕ) (g : ℝ → ℂ) (t : ℝ) : 0 ≤ Jn n g t := sum_nonneg fun _ _ => by positivity

lemma norm_le_Jn (n : ℕ) (g : ℝ → ℂ) (t : ℝ) : ‖g t‖ ≤ Jn n g t := by
  have h1 := single_le_sum (f := fun m => ‖iteratedDeriv m g t‖ / (m.factorial : ℝ))
    (fun m _ => by positivity) (mem_range.2 (Nat.succ_pos n))
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  exact h1

lemma norm_iter_le {m : ℕ} (hm : m ≤ n) (g : ℝ → ℂ) (t : ℝ) :
    ‖iteratedDeriv m g t‖ ≤ (m.factorial : ℝ) * Jn n g t := by
  have h1 := single_le_sum (f := fun m => ‖iteratedDeriv m g t‖ / (m.factorial : ℝ))
    (fun m _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hm))
  have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_le_iff₀ h2] at h1
  rw [mul_comm]; exact h1

lemma Jn_le_of {A : ℕ → ℝ} (h : ∀ m ≤ n, ‖iteratedDeriv m g t‖ ≤ (m.factorial : ℝ) * A m) :
    Jn n g t ≤ ∑ m ∈ range (n + 1), A m := by
  refine sum_le_sum fun m hm => ?_
  have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_le_iff₀ h2, mul_comm]
  exact h m (Nat.lt_succ_iff.1 (mem_range.1 hm))

lemma smooth_at {n m : ℕ} (hg : ContDiff ℝ n g) (hm : m ≤ n) (t : ℝ) : ContDiffAt ℝ m g t :=
  (hg.of_le (by exact_mod_cast hm)).contDiffAt

@[simp] lemma Jn_const (c : ℂ) (n : ℕ) (t : ℝ) : Jn n (fun _ => c) t = ‖c‖ := by
  rw [Jn, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos n))]
  · simp
  · intro m _ hm; rw [iteratedDeriv_const, if_neg hm]; simp

lemma Jn_add_le (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (t : ℝ) :
    Jn n (fun s => f s + g s) t ≤ Jn n f t + Jn n g t := by
  rw [Jn, Jn, Jn, ← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have h1 : iteratedDeriv m (fun s => f s + g s) t = iteratedDeriv m f t + iteratedDeriv m g t :=
    iteratedDeriv_add (smooth_at hf hm' t) (smooth_at hg hm' t)
  rw [h1, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)

lemma Jn_smul (c : ℂ) (n : ℕ) (g : ℝ → ℂ) (t : ℝ) : Jn n (fun s => c * g s) t = ‖c‖ * Jn n g t := by
  rw [Jn, Jn, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have h1 : iteratedDeriv m (fun s => c * g s) t = c * iteratedDeriv m g t :=
    iteratedDeriv_fun_const_smul_field (x := t) (n := m) c g
  rw [h1, norm_mul]; ring

lemma Jn_neg (n : ℕ) (g : ℝ → ℂ) (t : ℝ) : Jn n (fun s => -g s) t = Jn n g t := by
  have := Jn_smul (-1) n g t
  simpa using this

lemma Jn_sub_le (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (t : ℝ) :
    Jn n (fun s => f s - g s) t ≤ Jn n f t + Jn n g t := by
  have h1 := Jn_add_le hf hg.neg t
  rw [Jn_neg] at h1
  simpa only [sub_eq_add_neg] using h1

/-- **次可乘。** -/
lemma Jn_mul_le (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (t : ℝ) :
    Jn n (fun s => f s * g s) t ≤ Jn n f t * Jn n g t := by
  set a : ℕ → ℝ := fun m => ‖iteratedDeriv m f t‖ / (m.factorial : ℝ) with ha
  set b : ℕ → ℝ := fun m => ‖iteratedDeriv m g t‖ / (m.factorial : ℝ) with hb
  have ha0 : ∀ m, 0 ≤ a m := fun m => by positivity
  have hb0 : ∀ m, 0 ≤ b m := fun m => by positivity
  have h1 : ∀ m ≤ n, ‖iteratedDeriv m (fun s => f s * g s) t‖ ≤
      (m.factorial : ℝ) * ∑ i ∈ range (m + 1), a i * b (m - i) := by
    intro m hm
    have h2 : iteratedDeriv m (fun s => f s * g s) t = ∑ i ∈ range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i f t * iteratedDeriv (m - i) g t :=
      iteratedDeriv_fun_mul (smooth_at hf hm t) (smooth_at hg hm t)
    rw [h2, mul_sum]
    refine norm_sum_le_of_le _ fun i hi => le_of_eq ?_
    have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h3 : (m.factorial : ℝ) = m.choose i * i.factorial * (m - i).factorial := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi').symm
    have h4 : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    have h5 : ((m - i).factorial : ℝ) ≠ 0 := by exact_mod_cast (m - i).factorial_ne_zero
    rw [h3, ha, hb]; field_simp
  refine (Jn_le_of h1).trans ?_
  have h6 : Jn n f t * Jn n g t = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a i * b j := by
    rw [Jn, Jn, sum_mul_sum]
  rw [h6, sum_sigma', sum_sigma']
  refine Cluster.sum_le_of_injOn (fun p : (_ : ℕ) × ℕ => (⟨p.2, p.1 - p.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · intro p _; exact mul_nonneg (ha0 _) (hb0 _)
  · intro p hp
    obtain ⟨h7, h8⟩ := mem_sigma.1 hp
    have h7 := mem_range.1 h7; have h8 := mem_range.1 h8
    have h9 : p.1 - p.2 < n + 1 := by omega
    have h10 : p.2 < n + 1 := by omega
    exact mem_sigma.2 ⟨mem_range.2 h10, mem_range.2 h9⟩
  · rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq h
    obtain ⟨h7, h8⟩ := mem_sigma.1 hp
    obtain ⟨h9, h10⟩ := mem_sigma.1 hq
    have h7 := mem_range.1 h7; have h8 := mem_range.1 h8
    have h9 := mem_range.1 h9; have h10 := mem_range.1 h10
    simp only [Sigma.mk.injEq, heq_eq_eq] at h ⊢
    simp only at h8 h10
    omega
  · intro p _; exact le_rfl

lemma Jn_sum_le {β : Type*} (s : Finset β) {a : β → ℝ → ℂ} (h : ∀ i ∈ s, ContDiff ℝ n (a i)) (t : ℝ) :
    Jn n (fun r => ∑ i ∈ s, a i r) t ≤ ∑ i ∈ s, Jn n (a i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    have h1 : ContDiff ℝ n fun r => ∑ j ∈ s, a j r :=
      ContDiff.sum fun j hj => h j (mem_insert_of_mem hj)
    exact (Jn_add_le (h i (mem_insert_self _ _)) h1 t).trans
      (add_le_add le_rfl (ih fun j hj => h j (mem_insert_of_mem hj)))

lemma Jn_prod_le {β : Type*} (s : Finset β) {a : β → ℝ → ℂ} (h : ∀ i ∈ s, ContDiff ℝ n (a i)) (t : ℝ) :
    Jn n (fun r => ∏ i ∈ s, a i r) t ≤ ∏ i ∈ s, Jn n (a i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [prod_insert hi]
    have h1 : ContDiff ℝ n fun r => ∏ j ∈ s, a j r :=
      contDiff_prod fun j hj => h j (mem_insert_of_mem hj)
    exact (Jn_mul_le (h i (mem_insert_self _ _)) h1 t).trans
      (mul_le_mul_of_nonneg_left (ih fun j hj => h j (mem_insert_of_mem hj)) (Jn_nonneg _ _ _))

/-- 平移。 -/
lemma Jn_shift (n : ℕ) (g : ℝ → ℂ) (t s : ℝ) : Jn n (fun r => g (t + r)) s = Jn n g (t + s) := by
  unfold Jn
  refine sum_congr rfl fun m _ => ?_
  rw [iteratedDeriv_comp_const_add]

/-! ### 积分号下求导 -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma meas_iter {G : Ω → ℝ → ℂ} (hm : ∀ t, Measurable fun ω => G ω t)
    (hd : ∀ ω, ContDiff ℝ n (G ω)) : ∀ m ≤ n, ∀ t, Measurable fun ω => iteratedDeriv m (G ω) t
  | 0, _, t => by simpa using hm t
  | m + 1, h, t => by
    simp only [iteratedDeriv_succ]
    refine Jet.measurable_deriv_param (g := fun ω => iteratedDeriv m (G ω))
      (meas_iter hm hd m (by omega)) t fun ω => ?_
    exact ((hd ω).differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_of_succ_le h)) t

theorem iter_integral {G : Ω → ℝ → ℂ} (hm : ∀ t, Measurable fun ω => G ω t)
    (hd : ∀ ω, ContDiff ℝ n (G ω)) (hb : ∀ t₀, ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ ω, ∀ t ∈ Metric.ball t₀ 1,
      Jn n (G ω) t ≤ b ω) :
    ContDiff ℝ n (fun s => ∫ ω, G ω s ∂μ) ∧ ∀ m ≤ n, ∀ t,
      iteratedDeriv m (fun s => ∫ ω, G ω s ∂μ) t = ∫ ω, iteratedDeriv m (G ω) t ∂μ := by
  have hmm := meas_iter hm hd
  have hself : ∀ t : ℝ, t ∈ Metric.ball t 1 := fun t => Metric.mem_ball_self one_pos
  have hiter : ∀ m ≤ n, iteratedDeriv m (fun s => ∫ ω, G ω s ∂μ) =
      fun t => ∫ ω, iteratedDeriv m (G ω) t ∂μ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hmn
      rw [iteratedDeriv_succ, ih (by omega)]
      funext t
      obtain ⟨b, hbi, hb⟩ := hb t
      have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
        (F := fun s ω => iteratedDeriv m (G ω) s)
        (F' := fun s ω => iteratedDeriv (m + 1) (G ω) s)
        (bound := fun ω => ((m + 1).factorial : ℝ) * b ω) (Metric.ball_mem_nhds t one_pos)
        (Eventually.of_forall fun s => (hmm m (by omega) s).aestronglyMeasurable)
        ((hbi.const_mul (m.factorial : ℝ)).mono' (hmm m (by omega) t).aestronglyMeasurable
          (Eventually.of_forall fun ω => (norm_iter_le (by omega) _ _).trans
            (mul_le_mul_of_nonneg_left (hb ω t (hself t)) (by positivity))))
        (hmm (m + 1) hmn t).aestronglyMeasurable
        (Eventually.of_forall fun ω s hs => (norm_iter_le hmn _ _).trans
            (mul_le_mul_of_nonneg_left (hb ω s hs) (by positivity)))
        (hbi.const_mul _)
        (Eventually.of_forall fun ω s _ => by
          rw [iteratedDeriv_succ]
          exact (((hd ω).differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_of_succ_le hmn)) s).hasDerivAt)
      exact h1.2.deriv
  have hdiff : ∀ m < n, Differentiable ℝ (iteratedDeriv m fun s => ∫ ω, G ω s ∂μ) := by
    intro m hmn t
    rw [hiter m hmn.le]
    obtain ⟨b, hbi, hb⟩ := hb t
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
        (F := fun s ω => iteratedDeriv m (G ω) s)
        (F' := fun s ω => iteratedDeriv (m + 1) (G ω) s)
        (bound := fun ω => ((m + 1).factorial : ℝ) * b ω) (Metric.ball_mem_nhds t one_pos)
        (Eventually.of_forall fun s => (hmm m (by omega) s).aestronglyMeasurable)
        ((hbi.const_mul (m.factorial : ℝ)).mono' (hmm m (by omega) t).aestronglyMeasurable
          (Eventually.of_forall fun ω => (norm_iter_le (by omega) _ _).trans
            (mul_le_mul_of_nonneg_left (hb ω t (hself t)) (by positivity))))
        (hmm (m + 1) hmn t).aestronglyMeasurable
        (Eventually.of_forall fun ω s hs => (norm_iter_le hmn _ _).trans
            (mul_le_mul_of_nonneg_left (hb ω s hs) (by positivity)))
        (hbi.const_mul _)
        (Eventually.of_forall fun ω s _ => by
          rw [iteratedDeriv_succ]
          exact (((hd ω).differentiable_iteratedDeriv m (by exact_mod_cast hmn)) s).hasDerivAt)).2.differentiableAt
  refine ⟨contDiff_nat_iff_iteratedDeriv.2 ⟨fun m hmn => ?_, fun m hmn => hdiff m hmn⟩,
    fun m hmn t => congrFun (hiter m hmn) t⟩
  rw [hiter m hmn]
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨b, hbi, hb⟩ := hb t
  refine continuousAt_of_dominated (bound := fun ω => (m.factorial : ℝ) * b ω)
    (Eventually.of_forall fun s => (hmm m hmn s).aestronglyMeasurable) ?_ (hbi.const_mul _)
    (Eventually.of_forall fun ω => ((hd ω).continuous_iteratedDeriv m (by exact_mod_cast hmn)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds t one_pos] with s hs
  exact Eventually.of_forall fun ω => (norm_iter_le hmn _ _).trans
    (mul_le_mul_of_nonneg_left (hb ω s hs) (by positivity))

/-- 积分的射流不超过射流的界的积分。 -/
theorem Jn_integral_le {G : Ω → ℝ → ℂ} (hm : ∀ t, Measurable fun ω => G ω t)
    (hd : ∀ ω, ContDiff ℝ n (G ω)) (hb : ∀ t₀, ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ ω, ∀ t ∈ Metric.ball t₀ 1,
      Jn n (G ω) t ≤ b ω) (t : ℝ) {W : Ω → ℝ} (hW : Integrable W μ) (hGW : ∀ ω, Jn n (G ω) t ≤ W ω) :
    Jn n (fun s => ∫ ω, G ω s ∂μ) t ≤ ∫ ω, W ω ∂μ := by
  obtain ⟨_, h1⟩ := iter_integral hm hd hb
  have hmm := meas_iter hm hd
  have hi : ∀ m ∈ range (n + 1), Integrable (fun ω => ‖iteratedDeriv m (G ω) t‖ / (m.factorial : ℝ)) μ := by
    intro m hm
    have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
    exact (((hW.const_mul (m.factorial : ℝ)).mono' (hmm m hm' t).aestronglyMeasurable
      (Eventually.of_forall fun ω => (norm_iter_le hm' _ _).trans
        (mul_le_mul_of_nonneg_left (hGW ω) (by positivity)))).norm).div_const _
  calc Jn n (fun s => ∫ ω, G ω s ∂μ) t
      ≤ ∑ m ∈ range (n + 1), ∫ ω, ‖iteratedDeriv m (G ω) t‖ / (m.factorial : ℝ) ∂μ := by
        refine sum_le_sum fun m hm => ?_
        have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
        rw [h1 m hm' t, integral_div]
        exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫ ω, Jn n (G ω) t ∂μ := (integral_finsetSum _ hi).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ hi) hW hGW

/-! ### 整函数的射流 -/

/-- 实轴上的导数就是复导数。 -/
lemma iter_ofReal {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    ∀ m : ℕ, iteratedDeriv m (fun s : ℝ => H s) = fun s : ℝ => iteratedDeriv m H s
  | 0 => by simp
  | m + 1 => by
    rw [iteratedDeriv_succ, iter_ofReal hH m, iteratedDeriv_succ]
    funext s
    have h1 : DifferentiableAt ℂ (iteratedDeriv m H) (s : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hH.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).iterate_deriv m).differentiable (by simp) _
    exact h1.hasDerivAt.comp_ofReal.deriv

lemma contDiff_ofReal {H : ℂ → ℂ} (hH : Differentiable ℂ H) (n : ℕ) :
    ContDiff ℝ n fun s : ℝ => H s := by
  have h1 : ContDiff ℝ n H := (hH.contDiff (n := n)).restrict_scalars ℝ
  exact h1.comp Complex.ofRealCLM.contDiff

/-- **Cauchy 估计**：`|H| ≤ M` 于 `|z| ≤ 2`，则射流 `≤ 2 M`。 -/
theorem Jn_entire {H : ℂ → ℂ} (hH : Differentiable ℂ H) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖H z‖ ≤ M) (n : ℕ) : Jn n (fun s : ℝ => H s) 0 ≤ 2 * M := by
  have h1 : ∀ m ≤ n, ‖iteratedDeriv m (fun s : ℝ => H s) 0‖ ≤ (m.factorial : ℝ) * (M * (1 / 2) ^ m) := by
    intro m _
    rw [iter_ofReal hH m]
    simp only [Complex.ofReal_zero]
    have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := H) (c := 0) m
      (by norm_num : (0 : ℝ) < 2) hH.diffContOnCl fun z hz => h z (by
        rw [mem_sphere_zero_iff_norm] at hz; exact hz.le)
    refine h2.trans (le_of_eq ?_)
    rw [one_div, inv_pow]; field_simp
  refine (Jn_le_of h1).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hM
  have h3 := (summable_geometric_two).sum_le_tsum (range (n + 1)) fun i _ => by positivity
  rwa [tsum_geometric_two] at h3

end JetN

end ConformalPhi4
