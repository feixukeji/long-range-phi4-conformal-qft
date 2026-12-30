/-
`n` 阶射流版的抽取因子估计，以及两组数据之差的估计。
-/
import ConformalPhi4.JetN
import ConformalPhi4.AltExp

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace JetN

open IterDiff Jet

lemma iter_smul (c : ℂ) (m : ℕ) (g : ℝ → ℂ) (t : ℝ) :
    iteratedDeriv m (fun r => c * g r) t = c * iteratedDeriv m g t :=
  iteratedDeriv_fun_const_smul_field (x := t) (n := m) c g

/-- `exp (A + w B)` 的各阶导数对 `w` 解析。 -/
lemma iter_exp_diff {A B : ℝ → ℂ} : ∀ {n : ℕ}, ContDiff ℝ n A → ContDiff ℝ n B → ∀ m ≤ n, ∀ t,
    Differentiable ℂ fun w : ℂ => iteratedDeriv m (fun r => Complex.exp (A r + w * B r)) t := by
  intro n hA hB m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm t
    rcases m with _ | m
    · simp only [iteratedDeriv_zero]
      exact ((differentiable_const _).fun_add (differentiable_id.mul_const _)).cexp
    · have hdA : Differentiable ℝ A := hA.differentiable (by simp; omega)
      have hdB : Differentiable ℝ B := hB.differentiable (by simp; omega)
      have hcA : ContDiff ℝ m (deriv A) :=
        ((contDiff_succ_iff_deriv (n := m)).1 (hA.of_le (by exact_mod_cast hm))).2.2
      have hcB : ContDiff ℝ m (deriv B) :=
        ((contDiff_succ_iff_deriv (n := m)).1 (hB.of_le (by exact_mod_cast hm))).2.2
      have hH : ∀ w : ℂ, ContDiff ℝ m fun r => Complex.exp (A r + w * B r) := fun w =>
        ((hA.add (contDiff_const.mul hB)).cexp).of_le (by exact_mod_cast (by omega : m ≤ n))
      have h1 : ∀ w : ℂ, deriv (fun r => Complex.exp (A r + w * B r)) =
          fun r => Complex.exp (A r + w * B r) * (deriv A r + w * deriv B r) := fun w => by
        funext r
        exact (((hdA r).hasDerivAt.fun_add ((hdB r).hasDerivAt.const_mul w)).cexp).deriv
      have h2 : ∀ w : ℂ, iteratedDeriv (m + 1) (fun r => Complex.exp (A r + w * B r)) t =
          ∑ i ∈ range (m + 1), (m.choose i : ℂ) *
            iteratedDeriv i (fun r => Complex.exp (A r + w * B r)) t *
            (iteratedDeriv (m - i) (deriv A) t + w * iteratedDeriv (m - i) (deriv B) t) := by
        intro w
        rw [iteratedDeriv_succ', h1, iteratedDeriv_fun_mul (hH w).contDiffAt
          (hcA.add (contDiff_const.mul hcB)).contDiffAt]
        refine sum_congr rfl fun i _ => ?_
        have h3 : iteratedDeriv (m - i) (fun r => deriv A r + w * deriv B r) t =
            iteratedDeriv (m - i) (deriv A) t + iteratedDeriv (m - i) (fun r => w * deriv B r) t :=
          iteratedDeriv_add (smooth_at hcA (Nat.sub_le _ _) t)
            (smooth_at (contDiff_const.mul hcB) (Nat.sub_le _ _) t)
        rw [h3, iter_smul]
      simp only [h2]
      refine Differentiable.fun_sum fun i hi => ?_
      have hi' := mem_range.1 hi
      exact ((ih i hi' (by omega) t).const_mul _).fun_mul
        ((differentiable_const _).fun_add (differentiable_id.mul_const _))

variable {n : ℕ} {κ α : Type*} [DecidableEq α]

/-- 交错和的射流。 -/
theorem Jn_alt {H : (α → ℂ) → ℝ → ℂ} {t R' B : ℝ} (hR' : 1 < R')
    (hs : ∀ z, ContDiff ℝ n (H z))
    (hd : ∀ m ≤ n, ∀ z a, Differentiable ℂ fun w => iteratedDeriv m (H (Function.update z a w)) t)
    (hB : ∀ z : α → ℂ, (∀ a, ‖z a‖ ≤ R') → Jn n (H z) t ≤ B) (𝒜 : Finset α) :
    Jn n (fun r => ∑ S ∈ 𝒜.powerset, (-1) ^ (𝒜 \ S).card * H (ind S) r) t ≤
      (n + 1) * B * (2 / R') ^ 𝒜.card := by
  have h1 : ∀ m ≤ n, ‖iteratedDeriv m (fun r => ∑ S ∈ 𝒜.powerset, (-1) ^ (𝒜 \ S).card * H (ind S) r) t‖ ≤
      (m.factorial : ℝ) * (B * (2 / R') ^ 𝒜.card) := by
    intro m hm
    have h2 : iteratedDeriv m (fun r => ∑ S ∈ 𝒜.powerset, (-1) ^ (𝒜 \ S).card * H (ind S) r) t =
        alt 𝒜 fun z => iteratedDeriv m (H z) t := by
      rw [alt]
      have h3 := iteratedDeriv_fun_sum (n := m) (x := t) (I := 𝒜.powerset)
        (f := fun S r => (-1) ^ (𝒜 \ S).card * H (ind S) r) (𝕜 := ℝ)
        fun S _ => smooth_at (contDiff_const.mul (hs (ind S))) hm t
      rw [h3]
      refine sum_congr rfl fun S _ => ?_
      exact iter_smul _ m (H (ind S)) t
    rw [h2]
    have h4 := norm_alt_le hR' 𝒜 (H := fun z => iteratedDeriv m (H z) t) (B := m.factorial * B)
      ⟨fun z _ a => (hd m hm z a).differentiableOn, fun z hz => (norm_iter_le hm _ _).trans
        (mul_le_mul_of_nonneg_left (hB z hz) (by positivity))⟩
    rwa [mul_assoc] at h4
  refine (Jn_le_of h1).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- 代数恒等式。 -/
lemma alt_exp_eq (K : Finset κ) (s0 : ℝ → ℂ) (s : κ → ℝ → ℂ) (𝒜 : Finset α) (b : κ → ℂ)
    (e : α → κ → ℂ) (r : ℝ) : Complex.exp (lin K s0 s b r) *
      ∏ a ∈ 𝒜, (Complex.exp (∑ k ∈ K, e a k * s k r) - 1) =
      ∑ S ∈ 𝒜.powerset, (-1) ^ (𝒜 \ S).card *
        Complex.exp (lin K s0 s (par 𝒜 b e (ind S)) r) := by
  simp only [sub_eq_add_neg]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have h1 : lin K s0 s (par 𝒜 b e (ind S)) r =
      lin K s0 s b r + ∑ a ∈ S, ∑ k ∈ K, e a k * s k r := by
    unfold lin par
    rw [sum_comm, add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [sum_ind 𝒜 S (mem_powerset.1 hS), add_mul, sum_mul]
  rw [h1, Complex.exp_add, Complex.exp_sum, prod_const]
  ring

variable {K : Finset κ} {s0 : ℝ → ℂ} {s : κ → ℝ → ℂ} {t : ℝ}

lemma lin_smooth (h0 : ContDiff ℝ n s0) (h : ∀ k ∈ K, ContDiff ℝ n (s k)) (y : κ → ℂ) :
    ContDiff ℝ n (lin K s0 s y) :=
  h0.add (ContDiff.sum fun k hk => contDiff_const.mul (h k hk))

lemma lin_update (𝒜 : Finset α) (b : κ → ℂ) (e : α → κ → ℂ) (z : α → ℂ) (a : α) (w : ℂ) (r : ℝ) :
    lin K s0 s (par 𝒜 b e (Function.update z a w)) r =
      lin K s0 s (par (𝒜.erase a) b e z) r +
        w * (if a ∈ 𝒜 then ∑ k ∈ K, e a k * s k r else 0) := by
  have h1 : ∀ k, par 𝒜 b e (Function.update z a w) k = par (𝒜.erase a) b e z k +
      w * (if a ∈ 𝒜 then e a k else 0) := by
    intro k
    unfold par
    by_cases ha : a ∈ 𝒜
    · rw [← insert_erase ha, sum_insert (notMem_erase _ _), Function.update_self, erase_insert (notMem_erase _ _),
        if_pos (mem_insert_self _ _)]
      have h2 : ∑ a' ∈ 𝒜.erase a, Function.update z a w a' * e a' k = ∑ a' ∈ 𝒜.erase a, z a' * e a' k :=
        sum_congr rfl fun a' ha' => by rw [Function.update_of_ne (ne_of_mem_erase ha')]
      rw [h2]; ring
    · rw [if_neg ha, erase_eq_of_notMem ha, mul_zero, add_zero]
      congr 1
      exact sum_congr rfl fun a' ha' => by
        rw [Function.update_of_ne fun h => ha (by rw [← h]; exact ha')]
  unfold lin
  simp only [h1, add_mul, sum_add_distrib, add_assoc]
  congr 2
  split_ifs
  · rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  · simp

lemma lin_iter_diff (h0 : ContDiff ℝ n s0) (h : ∀ k ∈ K, ContDiff ℝ n (s k)) (𝒜 : Finset α)
    (b : κ → ℂ) (e : α → κ → ℂ) (z : α → ℂ) (a : α) {m : ℕ} (hm : m ≤ n) :
    Differentiable ℂ fun w =>
      iteratedDeriv m (fun r => Complex.exp (lin K s0 s (par 𝒜 b e (Function.update z a w)) r)) t := by
  simp only [lin_update]
  refine iter_exp_diff (lin_smooth h0 h _) ?_ m hm t
  split_ifs
  · exact ContDiff.sum fun k hk => contDiff_const.mul (h k hk)
  · exact contDiff_const

/-- **抽取因子的射流。** -/
theorem Jn_alt_exp (h0 : ContDiff ℝ n s0) (h : ∀ k ∈ K, ContDiff ℝ n (s k)) (𝒜 : Finset α) (b : κ → ℂ)
    (e : α → κ → ℂ) {R R' B : ℝ} (hR' : 1 < R')
    (hbd : ∀ y : κ → ℂ, (∀ k ∈ K, ‖y k‖ ≤ R) → Jn n (fun r => Complex.exp (lin K s0 s y r)) t ≤ B)
    (hy : ∀ z : α → ℂ, (∀ a, ‖z a‖ ≤ R') → ∀ k ∈ K, ‖par 𝒜 b e z k‖ ≤ R) :
    Jn n (fun r => Complex.exp (lin K s0 s b r) *
        ∏ a ∈ 𝒜, (Complex.exp (∑ k ∈ K, e a k * s k r) - 1)) t ≤ (n + 1) * B * (2 / R') ^ 𝒜.card := by
  simp only [alt_exp_eq]
  exact Jn_alt (H := fun z r => Complex.exp (lin K s0 s (par 𝒜 b e z) r)) hR'
    (fun z => (lin_smooth h0 h _).cexp) (fun m hm z a => lin_iter_diff h0 h 𝒜 b e z a hm)
    (fun z hz => hbd _ (hy z hz)) 𝒜

variable {s0' : ℝ → ℂ} {s' : κ → ℝ → ℂ}

/-- **两组抽取因子之差的射流。** -/
theorem Jn_alt_exp_sub (h0 : ContDiff ℝ n s0) (h : ∀ k ∈ K, ContDiff ℝ n (s k))
    (h0' : ContDiff ℝ n s0') (h' : ∀ k ∈ K, ContDiff ℝ n (s' k)) (𝒜 : Finset α) (b : κ → ℂ)
    (e : α → κ → ℂ) {R R' B : ℝ} (hR' : 1 < R')
    (hbd : ∀ y : κ → ℂ, (∀ k ∈ K, ‖y k‖ ≤ R) → Jn n (fun r => Complex.exp (lin K s0 s y r) -
      Complex.exp (lin K s0' s' y r)) t ≤ B)
    (hy : ∀ z : α → ℂ, (∀ a, ‖z a‖ ≤ R') → ∀ k ∈ K, ‖par 𝒜 b e z k‖ ≤ R) :
    Jn n (fun r => Complex.exp (lin K s0 s b r) *
        ∏ a ∈ 𝒜, (Complex.exp (∑ k ∈ K, e a k * s k r) - 1) - Complex.exp (lin K s0' s' b r) *
        ∏ a ∈ 𝒜, (Complex.exp (∑ k ∈ K, e a k * s' k r) - 1)) t ≤ (n + 1) * B * (2 / R') ^ 𝒜.card := by
  simp only [alt_exp_eq, ← sum_sub_distrib, ← mul_sub]
  have c1 := fun z => (lin_smooth h0 h (par 𝒜 b e z)).cexp
  have c2 := fun z => (lin_smooth h0' h' (par 𝒜 b e z)).cexp
  refine Jn_alt (H := fun z r => Complex.exp (lin K s0 s (par 𝒜 b e z) r) -
    Complex.exp (lin K s0' s' (par 𝒜 b e z) r)) hR' (fun z => (c1 z).sub (c2 z))
    (fun m hm z a => ?_) (fun z hz => hbd _ (hy z hz)) 𝒜
  have h3 : ∀ z, iteratedDeriv m (fun r => Complex.exp (lin K s0 s (par 𝒜 b e z) r) -
      Complex.exp (lin K s0' s' (par 𝒜 b e z) r)) t =
      iteratedDeriv m (fun r => Complex.exp (lin K s0 s (par 𝒜 b e z) r)) t -
      iteratedDeriv m (fun r => Complex.exp (lin K s0' s' (par 𝒜 b e z) r)) t := fun z =>
    iteratedDeriv_sub (smooth_at (c1 z) hm t) (smooth_at (c2 z) hm t)
  simp only [h3]
  exact (lin_iter_diff h0 h 𝒜 b e z a hm).fun_sub (lin_iter_diff h0' h' 𝒜 b e z a hm)

end JetN

end ConformalPhi4
