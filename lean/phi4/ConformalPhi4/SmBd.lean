/-
光滑场的几何型的界：`Bdd U n A λ f`：`|∂^l f(x)| ≤ A λ^{|l|}`，`|l| ≤ n`，`x ∈ U`。

对加法、数乘、乘积、卷积都稳定。另有补偿的迭代 `it`：`f_{q+1} = f_q - α_{i-q-1} * f_q`（引理 15.8）。
-/
import ConformalPhi4.CompKer

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice

/-- 几何型的界。 -/
def Bdd (U : Set E3) (n : ℕ) (A lam : ℝ) (f : Sm) : Prop := ∀ l : List (Fin 3), l.length ≤ n → ∀ x ∈ U, |(pw l f : E3 → ℝ) x| ≤ A * lam ^ l.length

namespace Bdd

variable {U V : Set E3} {n m : ℕ} {A A' lam lam' : ℝ} {f g : Sm}

lemma mono (h : Bdd U n A lam f) (hU : V ⊆ U) (hn : m ≤ n) (hA : A ≤ A') (hA0 : 0 ≤ A) (hl0 : 0 ≤ lam) (hl : lam ≤ lam') : Bdd V m A' lam' f :=
  fun l hl' x hx => (h l (hl'.trans hn) x (hU hx)).trans
    (mul_le_mul hA (pow_le_pow_left₀ hl0 hl _) (pow_nonneg hl0 _) (hA0.trans hA))

lemma add (h : Bdd U n A lam f) (h' : Bdd U n A' lam g) : Bdd U n (A + A') lam (f + g) := fun l hl x hx => by
  rw [map_add]
  show |(pw l f : E3 → ℝ) x + (pw l g : E3 → ℝ) x| ≤ _
  rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (h l hl x hx) (h' l hl x hx))

lemma neg (h : Bdd U n A lam f) : Bdd U n A lam (-f) := fun l hl x hx => by
  rw [map_neg]
  show |-(pw l f : E3 → ℝ) x| ≤ _
  rw [abs_neg]; exact h l hl x hx

lemma sub (h : Bdd U n A lam f) (h' : Bdd U n A' lam g) : Bdd U n (A + A') lam (f - g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma zero (hA : 0 ≤ A) (hl : 0 ≤ lam) : Bdd U n A lam (0 : Sm) := fun l _ x _ => by
  rw [map_zero]; show |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity

lemma smul (c : ℝ) (h : Bdd U n A lam f) : Bdd U n (|c| * A) lam (c • f) := fun l hl x hx => by
  rw [map_smul]
  show |c * (pw l f : E3 → ℝ) x| ≤ _
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h l hl x hx) (abs_nonneg _)

lemma sum {ι : Type*} (s : Finset ι) {F : ι → Sm} {a : ι → ℝ} (hl : 0 ≤ lam) (h : ∀ i ∈ s, Bdd U n (a i) lam (F i)) :
    Bdd U n (∑ i ∈ s, a i) lam (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero le_rfl hl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma pdv (h : Bdd U (n + 1) A lam f) (ν : Fin 3) : Bdd U n (A * lam) lam (pd ν f) := fun l hl x hx => by
  have h1 := h (l ++ [ν]) (by simp; omega) x hx
  rw [pw_append] at h1
  refine h1.trans (le_of_eq ?_)
  rw [List.length_append, List.length_singleton, pow_succ]; ring

end Bdd

/-- 乘积。 -/
noncomputable def ml (a : Sm) : Sm →ₗ[ℝ] Sm where
  toFun f := ⟨fun x => (a : E3 → ℝ) x * (f : E3 → ℝ) x, (sm a).mul (sm f)⟩
  map_add' f g := by ext x; exact mul_add ((a : E3 → ℝ) x) ((f : E3 → ℝ) x) ((g : E3 → ℝ) x)
  map_smul' c f := by ext x; exact mul_left_comm ((a : E3 → ℝ) x) c ((f : E3 → ℝ) x)

@[simp] lemma ml_apply (a f : Sm) (x : E3) : (ml a f : E3 → ℝ) x = (a : E3 → ℝ) x * (f : E3 → ℝ) x := rfl

lemma pd_ml (ν : Fin 3) (a f : Sm) : pd ν (ml a f) = ml (pd ν a) f + ml a (pd ν f) := by
  refine Subtype.ext (funext fun x => ?_)
  rw [pd_apply]
  have h := (sm_diff a x).hasFDerivAt.mul (sm_diff f x).hasFDerivAt
  show fderiv ℝ ((a : E3 → ℝ) * (f : E3 → ℝ)) x _ = (pd ν a : E3 → ℝ) x * (f : E3 → ℝ) x + (a : E3 → ℝ) x * (pd ν f : E3 → ℝ) x
  rw [h.fderiv, pd_apply, pd_apply]
  simp; ring

lemma Bdd.mul {U : Set E3} : ∀ {n : ℕ} {A A' lam mu : ℝ} {a f : Sm}, 0 ≤ A → 0 ≤ A' → 0 ≤ lam → 0 ≤ mu →
    Bdd U n A lam a → Bdd U n A' mu f → Bdd U n (A * A') (lam + mu) (ml a f)
  | n, A, A', lam, mu, a, f, hA, hA', hl, hm, ha, hf => fun l => by
    induction l using List.reverseRecOn generalizing n A A' a f with
    | nil =>
      intro _ x hx
      have h1 := ha [] (Nat.zero_le _) x hx
      have h2 := hf [] (Nat.zero_le _) x hx
      simp only [pw_nil, List.length_nil, pow_zero, mul_one, ml_apply] at *
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hA
    | append_singleton l ν ih =>
      intro hn x hx
      rw [List.length_append, List.length_singleton] at hn ⊢
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [pw_append]
      show |(pw l (pd ν (ml a f)) : E3 → ℝ) x| ≤ _
      rw [pd_ml, map_add]
      have h1 := ih n (A * lam) A' (pd ν a) f (mul_nonneg hA hl) hA' (ha.pdv ν) (hf.mono subset_rfl (Nat.le_succ n) le_rfl hA' hm le_rfl) (by omega) x hx
      have h2 := ih n A (A' * mu) a (pd ν f) hA (mul_nonneg hA' hm) (ha.mono subset_rfl (Nat.le_succ n) le_rfl hA hl le_rfl) (hf.pdv ν) (by omega) x hx
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      rw [pow_succ]; ring

/-- 在开集上为零的场，各阶导数为零。 -/
lemma pw_loc {U : Set E3} (hU : IsOpen U) {f : Sm} (h : ∀ x ∈ U, (f : E3 → ℝ) x = 0) (l : List (Fin 3)) :
    ∀ x ∈ U, (pw l f : E3 → ℝ) x = 0 := by
  induction l with
  | nil => exact h
  | cons ν l ih => exact pd_loc hU ν ih

/-- 支在闭集 `R` 中的场只需在 `R` 上估计。 -/
lemma Bdd.of_supp {R : Set E3} (hR : IsClosed R) {n : ℕ} {A lam : ℝ} {f : Sm} (hA : 0 ≤ A) (hl : 0 ≤ lam) (hf : ∀ x ∉ R, (f : E3 → ℝ) x = 0)
    (h : Bdd R n A lam f) : Bdd univ n A lam f := fun l hn x _ => by
  by_cases hx : x ∈ R
  · exact h l hn x hx
  · rw [pw_loc hR.isOpen_compl (fun y hy => hf y hy) l x hx, abs_zero]; positivity

/-- 卷积。 -/
lemma Bdd.cvl {ρ f : Sm} (hρ : Cs ρ) {n : ℕ} {A lam : ℝ} (h : Bdd univ n A lam f) : Bdd univ n (CD.n1 ρ * A) lam (FC.cvl ρ f) :=
  fun l hl x _ => by
    rw [pw_cvl_right hρ, mul_assoc]
    exact cvl_bd hρ fun z _ => h l hl _ (mem_univ _)

/-! ### 补偿的迭代 -/

namespace CD

variable (D : CD) {L : ℕ}

open Classical in
/-- `α_j`，`j = 0` 时取零。 -/
noncomputable def alf (L j : ℕ) : Sm := if h : 2 ≤ L ∧ 1 ≤ j then D.al h.1 h.2 else 0

/-- `f_q`，源的尺度是 `L^i`。 -/
noncomputable def it (L i : ℕ) : ℕ → Sm → Sm
  | 0, f => f
  | q + 1, f => it L i q f - cvl (D.alf L (i - (q + 1))) (it L i q f)

lemma alf_eq (hL : 2 ≤ L) {j : ℕ} (hj : 1 ≤ j) : D.alf L j = D.al hL hj := dif_pos ⟨hL, hj⟩

lemma alf_cpt (j : ℕ) : Cs (D.alf L j) := by
  unfold alf; split_ifs with h
  · exact D.al_cpt h.1 h.2
  · exact HasCompactSupport.zero

/-- `K = 1 + ∫|ρ|`。 -/
noncomputable def Kρ : ℝ := 1 + n1 D.ρ

lemma n1ρ_ge : 1 ≤ n1 D.ρ := by
  have h1 := norm_integral_le_integral_norm (μ := (volume : Measure E3)) (D.ρ : E3 → ℝ)
  rw [D.ρ1, norm_one] at h1
  exact h1

lemma Kρ_ge : 2 ≤ D.Kρ := by unfold Kρ; linarith [D.n1ρ_ge]

lemma alf_n1 (j : ℕ) : n1 (D.alf L j) ≤ n1 D.ρ := by
  unfold alf; split_ifs with h
  · exact D.al_n1 h.1 h.2
  · unfold n1
    have : ∀ z : E3, |((0 : Sm) : E3 → ℝ) z| = 0 := fun z => abs_zero
    simp only [this, integral_zero]; exact n1_nonneg D.ρ

lemma it_bd (i : ℕ) {n : ℕ} {A lam : ℝ} {f : Sm} (hA : 0 ≤ A) (hl : 0 ≤ lam) (h : Bdd univ n A lam f) :
    ∀ q, Bdd univ n (D.Kρ ^ q * A) lam (D.it L i q f)
  | 0 => by simpa [it] using h
  | q + 1 => by
    have h1 := it_bd i hA hl h q
    have hK := D.Kρ_ge
    have h0 : 0 ≤ D.Kρ ^ q * A := by positivity
    have h2 := h1.sub (h1.cvl (D.alf_cpt (L := L) (i - (q + 1))))
    refine h2.mono subset_rfl le_rfl ?_ ?_ hl le_rfl
    · have := mul_le_mul_of_nonneg_right (D.alf_n1 (L := L) (i - (q + 1))) h0
      rw [pow_succ]; unfold Kρ at *; nlinarith
    · have := mul_nonneg (n1_nonneg (D.alf L (i - (q + 1)))) h0; linarith

/-- **引理 15.8 的估计**：最后一步损失两阶导数，换来 `L^{2(i-q-1)}`。 -/
theorem it_res (hL : 2 ≤ L) (i : ℕ) {n : ℕ} {A lam : ℝ} {f : Sm} (hA : 0 ≤ A) (hl : 0 ≤ lam) (h : Bdd univ (n + 2) A lam f)
    {q : ℕ} (hq : q + 1 < i) :
    Bdd univ n (9 * n1 D.ρ * ((L : ℝ) ^ (i - (q + 1)) * lam) ^ 2 * (D.Kρ ^ q * A)) lam (D.it L i (q + 1) f) := fun l hn x _ => by
  have h1 := D.it_bd (L := L) i hA hl h q
  have hj : 1 ≤ i - (q + 1) := by omega
  show |(pw l (D.it L i q f - cvl (D.alf L (i - (q + 1))) (D.it L i q f)) : E3 → ℝ) x| ≤ _
  rw [map_sub, pw_cvl_right (D.alf_cpt _), D.alf_eq hL hj]
  show |(pw l (D.it L i q f) : E3 → ℝ) x - (cvl (D.al hL hj) (pw l (D.it L i q f)) : E3 → ℝ) x| ≤ _
  rw [abs_sub_comm]
  have h2 := app_err (α := D.al hL hj) (f := pw l (D.it L i q f)) (D.al_cpt hL hj) (D.al_even hL hj) (D.al_one hL hj)
    (r := (L : ℝ) ^ (i - (q + 1))) (κ := n1 D.ρ) (M := D.Kρ ^ q * A * lam ^ (l.length + 2)) (fun x hx => D.al_supp hL hj hx) (D.al_n1 hL hj)
    (by positivity) (fun ν ν' y => by
      have := h1 (ν' :: ν :: l) (by simp only [List.length_cons]; omega) y (mem_univ _)
      simpa using this) x
  refine h2.trans (le_of_eq ?_)
  rw [pow_add, mul_pow]; ring

/-- 望远镜求和。 -/
lemma it_tel (i m : ℕ) (f : Sm) : ∑ q ∈ Finset.range m, cvl (D.alf L (i - (q + 1))) (D.it L i q f) = f - D.it L i m f := by
  induction m with
  | zero => simp [it]
  | succ m ih => rw [Finset.sum_range_succ, ih, it]; abel

/-- 支集：`f` 在 `y` 的 `L^i` 邻域中为零时 `f_q(y) = 0`。 -/
lemma it_supp (hL : 2 ≤ L) (i : ℕ) (f : Sm) : ∀ q, q < i → ∀ y : E3,
    (∀ z, ‖z - y‖ ≤ (L : ℝ) ^ i - (L : ℝ) ^ (i - q) → (f : E3 → ℝ) z = 0) → (D.it L i q f : E3 → ℝ) y = 0
  | 0, _, y, h => h y (by simp)
  | q + 1, hq, y, h => by
    have hj : 1 ≤ i - (q + 1) := by omega
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have e : (L : ℝ) ^ (i - q) = (L : ℝ) ^ (i - (q + 1)) * L := by rw [← pow_succ]; congr 1; omega
    have hp : (0 : ℝ) < (L : ℝ) ^ (i - (q + 1)) := by positivity
    show (D.it L i q f : E3 → ℝ) y - (cvl (D.alf L (i - (q + 1))) (D.it L i q f) : E3 → ℝ) y = 0
    have h1 : (D.it L i q f : E3 → ℝ) y = 0 := it_supp hL i f q (by omega) y fun z hz => h z (by rw [e] at hz; nlinarith)
    rw [h1, zero_sub, neg_eq_zero, cvl_apply (D.alf_cpt _), D.alf_eq hL hj]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    show (D.al hL hj : E3 → ℝ) z * (D.it L i q f : E3 → ℝ) (y - z) = 0
    by_cases hz : (L : ℝ) ^ (i - (q + 1)) < ‖z‖
    · rw [D.al_supp hL hj hz, zero_mul]
    · push Not at hz
      rw [it_supp hL i f q (by omega) (y - z) fun w hw => h w ?_, mul_zero]
      have h2 := norm_sub_le (w - (y - z)) z
      rw [show w - (y - z) - z = w - y by abel] at h2
      rw [e] at hw
      nlinarith

lemma it_cpt (i : ℕ) {f : Sm} (hf : Cs f) : ∀ q, Cs (D.it L i q f)
  | 0 => hf
  | q + 1 => by
    have h1 := it_cpt i hf q
    have h2 : Cs (cvl (D.alf L (i - (q + 1))) (D.it L i q f)) := by
      unfold Cs cvl; rw [dif_pos (D.alf_cpt _)]
      exact HasCompactSupport.convolution _ (D.alf_cpt _) h1
    exact HasCompactSupport.sub h1 h2

end CD

end FC

end Flow

end ConformalPhi4
