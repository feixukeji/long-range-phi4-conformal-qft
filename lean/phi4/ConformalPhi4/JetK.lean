/-
活动度的范数所用的射流：六阶。名称与 `Jet`（二阶）平行，但定义在 `JetK` 中。

提取 `1, φ², φ⁴` 之后要用六阶 Taylor 展开（引理 9.7(b)），所以活动度的范数取到六阶；[2] 的范数是九阶的，
所以 [2] 的上界蕴涵这里的上界。
-/
import ConformalPhi4.JetAlt
import ConformalPhi4.ParamInt

open Finset MeasureTheory Filter Topology

namespace ConformalPhi4

namespace JetK

open JetN

/-- 范数的导数阶。 -/
def nj : ℕ := 6

/-- 在 `t` 处 `nj` 次连续可导。 -/
def D2at (g : ℝ → ℂ) (t : ℝ) : Prop := ContDiffAt ℝ nj g t

/-- 射流的范数。 -/
noncomputable def J (g : ℝ → ℂ) (t : ℝ) : ℝ := Jn nj g t

variable {f g : ℝ → ℂ} {t : ℝ}

lemma smooth_iff : ContDiff ℝ nj g ↔ ∀ t, D2at g t := contDiff_iff_contDiffAt

lemma D2at.le (h : D2at g t) {m : ℕ} (hm : m ≤ nj) : ContDiffAt ℝ m g t := h.of_le (by exact_mod_cast hm)

lemma D2at.diff (h : D2at g t) : DifferentiableAt ℝ g t :=
  h.differentiableAt (by simp [nj])

/-- 与二阶射流的关系。 -/
lemma D2at.two (h : D2at g t) : Jet.D2at g t := by
  have h2 : ContDiffAt ℝ 2 g t := h.le (m := 2) (by simp [nj])
  have h1 : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 g s := h2.eventually (by simp)
  refine ⟨h1.mono fun s hs => hs.differentiableAt (by norm_num), ?_⟩
  have h3 : ContDiffAt ℝ 1 (iteratedDeriv 1 g) t := by
    have := h2.fderiv_right (m := 1) (by norm_num)
    have h4 : iteratedDeriv 1 g = fun s => fderiv ℝ g s 1 := by
      funext s; rw [iteratedDeriv_one]; rfl
    rw [h4]
    exact this.clm_apply contDiffAt_const
  rw [iteratedDeriv_one] at h3
  exact h3.differentiableAt (by norm_num)

lemma J_two (g : ℝ → ℂ) (t : ℝ) : Jet.J g t ≤ J g t := by
  have h1 : Jet.J g t = Jn 2 g t := by
    unfold Jet.J Jn
    simp [Finset.sum_range_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h1]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by simp [nj])) fun _ _ _ => by positivity

lemma J_nonneg (g : ℝ → ℂ) (t : ℝ) : 0 ≤ J g t := Jn_nonneg _ _ _

lemma norm_le_J (g : ℝ → ℂ) (t : ℝ) : ‖g t‖ ≤ J g t := norm_le_Jn _ _ _

lemma norm_deriv_le_J (g : ℝ → ℂ) (t : ℝ) : ‖deriv g t‖ ≤ J g t :=
  (Jet.norm_deriv_le_J g t).trans (J_two g t)

lemma D2at.of_eventuallyEq (h : D2at g t) (he : f =ᶠ[𝓝 t] g) : D2at f t :=
  ContDiffAt.congr_of_eventuallyEq h he

lemma J_congr (he : f =ᶠ[𝓝 t] g) : J f t = J g t := by
  unfold J Jn
  exact sum_congr rfl fun m _ => by rw [he.iteratedDeriv_eq m]

lemma d2at_const (c : ℂ) (t : ℝ) : D2at (fun _ => c) t := contDiffAt_const

@[simp] lemma J_const (c : ℂ) (t : ℝ) : J (fun _ => c) t = ‖c‖ := Jn_const _ _ _

lemma D2at.add (hf : D2at f t) (hg : D2at g t) : D2at (fun s => f s + g s) t := ContDiffAt.add hf hg

lemma J_add_le (hf : D2at f t) (hg : D2at g t) : J (fun s => f s + g s) t ≤ J f t + J g t := by
  rw [J, J, J, Jn, Jn, Jn, ← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have h1 : iteratedDeriv m (fun s => f s + g s) t = iteratedDeriv m f t + iteratedDeriv m g t :=
    iteratedDeriv_fun_add (hf.le hm') (hg.le hm')
  rw [h1, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)

lemma D2at.mul (hf : D2at f t) (hg : D2at g t) : D2at (fun s => f s * g s) t := ContDiffAt.mul hf hg

/-- 射流的范数次可乘。 -/
lemma J_mul_le (hf : D2at f t) (hg : D2at g t) : J (fun s => f s * g s) t ≤ J f t * J g t := by
  set n := nj
  set a : ℕ → ℝ := fun m => ‖iteratedDeriv m f t‖ / (m.factorial : ℝ) with ha
  set b : ℕ → ℝ := fun m => ‖iteratedDeriv m g t‖ / (m.factorial : ℝ) with hb
  have ha0 : ∀ m, 0 ≤ a m := fun m => by positivity
  have hb0 : ∀ m, 0 ≤ b m := fun m => by positivity
  have h1 : ∀ m ≤ n, ‖iteratedDeriv m (fun s => f s * g s) t‖ ≤
      (m.factorial : ℝ) * ∑ i ∈ range (m + 1), a i * b (m - i) := by
    intro m hm
    have h2 : iteratedDeriv m (fun s => f s * g s) t = ∑ i ∈ range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i f t * iteratedDeriv (m - i) g t :=
      iteratedDeriv_fun_mul (hf.le hm) (hg.le hm)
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
  have h6 : J f t * J g t = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a i * b j := by
    rw [J, J, Jn, Jn, sum_mul_sum]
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

lemma D2at.neg (hg : D2at g t) : D2at (fun s => -g s) t := ContDiffAt.neg hg

lemma J_neg (g : ℝ → ℂ) (t : ℝ) : J (fun s => -g s) t = J g t := Jn_neg _ _ _

lemma D2at.sub (hf : D2at f t) (hg : D2at g t) : D2at (fun s => f s - g s) t := ContDiffAt.sub hf hg

lemma J_sub_le (hf : D2at f t) (hg : D2at g t) : J (fun s => f s - g s) t ≤ J f t + J g t := by
  have h1 := J_add_le hf hg.neg
  rw [J_neg] at h1
  simpa only [sub_eq_add_neg] using h1

lemma J_smul_le (c : ℂ) (_hg : D2at g t) : J (fun s => c * g s) t ≤ ‖c‖ * J g t :=
  (Jn_smul c nj g t).le

lemma D2at.sum {β : Type*} (s : Finset β) {a : β → ℝ → ℂ} (h : ∀ i ∈ s, D2at (a i) t) :
    D2at (fun r => ∑ i ∈ s, a i r) t := ContDiffAt.sum h

lemma J_sum_le {β : Type*} (s : Finset β) {a : β → ℝ → ℂ} (h : ∀ i ∈ s, D2at (a i) t) :
    J (fun r => ∑ i ∈ s, a i r) t ≤ ∑ i ∈ s, J (a i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    have h1 := h i (mem_insert_self _ _)
    have h2 := fun j hj => h j (mem_insert_of_mem hj)
    exact (J_add_le h1 (D2at.sum s h2)).trans (add_le_add le_rfl (ih h2))

lemma D2at.prod {β : Type*} (s : Finset β) {a : β → ℝ → ℂ} (h : ∀ i ∈ s, D2at (a i) t) :
    D2at (fun r => ∏ i ∈ s, a i r) t := contDiffAt_prod h

lemma J_prod_le {β : Type*} (s : Finset β) {a : β → ℝ → ℂ} (h : ∀ i ∈ s, D2at (a i) t) :
    J (fun r => ∏ i ∈ s, a i r) t ≤ ∏ i ∈ s, J (a i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [prod_insert hi]
    have h1 := h i (mem_insert_self _ _)
    have h2 := fun j hj => h j (mem_insert_of_mem hj)
    exact (J_mul_le h1 (D2at.prod s h2)).trans (mul_le_mul_of_nonneg_left (ih h2) (J_nonneg _ _))

lemma D2at.cexp (hg : D2at g t) : D2at (fun s => Complex.exp (g s)) t := ContDiffAt.cexp hg

/-! ### 伸缩 -/

lemma D2at.scale {c : ℝ} (h : D2at g (c * t)) : D2at (fun s => g (c * s)) t := by
  have h1 : ContDiffAt ℝ nj (fun s : ℝ => c * s) t := contDiffAt_const.mul contDiffAt_id
  exact ContDiffAt.comp t h h1

/-- 方向缩小 `λ` 倍时，`m` 阶导数缩小 `λ^m` 倍。 -/
lemma iter_scale {c : ℝ} (h : ∀ t, D2at g t) {m : ℕ} (hm : m ≤ nj) :
    iteratedDeriv m (fun s => g (c * s)) 0 = (c : ℂ) ^ m * iteratedDeriv m g 0 := by
  have h1 : ContDiff ℝ m g := (smooth_iff.2 h).of_le (by exact_mod_cast hm)
  have h3 := congrFun (iteratedDeriv_comp_const_smul h1 c) 0
  rw [mul_zero] at h3
  rw [h3, Complex.real_smul]; push_cast; ring

/-- 方向缩小 `λ` 倍时，射流中的导数部分缩小 `λ` 倍。 -/
lemma J_scale {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hg : ∀ t, D2at g t) :
    J (fun s => g (lam * s)) 0 ≤ ‖g 0‖ + lam * J g 0 := by
  have h2 : J (fun s => g (lam * s)) 0 = ∑ m ∈ range (nj + 1), lam ^ m * (‖iteratedDeriv m g 0‖ / m.factorial) := by
    unfold J Jn
    refine sum_congr rfl fun m hm => ?_
    rw [iter_scale hg (Nat.lt_succ_iff.1 (mem_range.1 hm)), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg h0, mul_div_assoc]
  rw [h2, J, Jn, sum_range_succ', sum_range_succ', mul_add, mul_sum]
  simp only [pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have h3 : ∑ m ∈ range nj, lam ^ (m + 1) * (‖iteratedDeriv (m + 1) g 0‖ / (m + 1).factorial) ≤
      ∑ m ∈ range nj, lam * (‖iteratedDeriv (m + 1) g 0‖ / (m + 1).factorial) :=
    sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
      (by rw [pow_succ]; exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)) (by positivity)
  have h4 := mul_nonneg h0 (norm_nonneg (g 0))
  linarith

/-! ### 抽取因子 -/

section alt
variable {κ α : Type*} [DecidableEq α] {K : Finset κ} {s0 : ℝ → ℂ} {s : κ → ℝ → ℂ}

theorem J_alt_exp (h0 : ∀ t, D2at s0 t) (h : ∀ k ∈ K, ∀ t, D2at (s k) t) (𝒜 : Finset α) (b : κ → ℂ)
    (e : α → κ → ℂ) {R R' B : ℝ} (hR' : 1 < R')
    (hbd : ∀ y : κ → ℂ, (∀ k ∈ K, ‖y k‖ ≤ R) → J (fun r => Complex.exp (Jet.lin K s0 s y r)) t ≤ B)
    (hy : ∀ z : α → ℂ, (∀ a, ‖z a‖ ≤ R') → ∀ k ∈ K, ‖Jet.par 𝒜 b e z k‖ ≤ R) :
    J (fun r => Complex.exp (Jet.lin K s0 s b r) *
        ∏ a ∈ 𝒜, (Complex.exp (∑ k ∈ K, e a k * s k r) - 1)) t ≤ 7 * B * (2 / R') ^ 𝒜.card := by
  have h1 := Jn_alt_exp (n := nj) (t := t) (smooth_iff.2 h0) (fun k hk => smooth_iff.2 (h k hk)) 𝒜 b e
    hR' hbd hy
  have h2 : ((nj : ℕ) : ℝ) + 1 = 7 := by norm_num [nj]
  rwa [h2] at h1

end alt

/-! ### 积分号下求导 -/

section int
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem d2at_integral {g : Ω → ℝ → ℂ} (hm : ∀ t, Measurable fun ω => g ω t)
    (hd : ∀ ω t, D2at (g ω) t)
    (hb : ∀ t₀, ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ ω, ∀ t ∈ Metric.ball t₀ 1, J (g ω) t ≤ b ω) (t : ℝ) :
    D2at (fun s => ∫ ω, g ω s ∂μ) t :=
  smooth_iff.1 (iter_integral hm (fun ω => smooth_iff.2 (hd ω)) hb).1 t

theorem J_integral_le {g : Ω → ℝ → ℂ} (hm : ∀ t, Measurable fun ω => g ω t)
    (hd : ∀ ω t, D2at (g ω) t)
    (hb : ∀ t₀, ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ ω, ∀ t ∈ Metric.ball t₀ 1, J (g ω) t ≤ b ω) (t : ℝ)
    {B : Ω → ℝ} (hB : Integrable B μ) (hgB : ∀ ω, J (g ω) t ≤ B ω) :
    J (fun s => ∫ ω, g ω s ∂μ) t ≤ ∫ ω, B ω ∂μ :=
  Jn_integral_le hm (fun ω => smooth_iff.2 (hd ω)) hb t hB hgB

end int

end JetK

end ConformalPhi4
