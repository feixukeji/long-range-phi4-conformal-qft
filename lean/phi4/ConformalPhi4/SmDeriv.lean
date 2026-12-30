/-
光滑场的各阶偏导数，以“字”（`Fin 3` 的列表）标记。

* `pw l`：依次求偏导数；`iter_word`：等于 `iteratedFDeriv` 在坐标方向上的值；
* `iter_bd`：`‖D^n f(x)‖ ≤ Σ_{|l| = n} |∂^l f(x)|`；
* `sup_int`：紧支时 `|f(x)| ≤ ∫ |∂₀∂₁∂₂ f|`；
* `sum_sm`：各阶导数的上确界可和时，级数的和仍光滑，并可以逐项求导。
-/
import ConformalPhi4.FieldC
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Marginal

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

/-- 坐标方向。 -/
noncomputable def ev (ν : Fin 3) : E3 := Pi.single ν 1

lemma norm_ev (ν : Fin 3) : ‖ev ν‖ = 1 := by rw [ev, Pi.norm_single, norm_one]

/-- `∂^l`，`l` 是一个字。 -/
noncomputable def pw : List (Fin 3) → Module.End ℝ Sm
  | [] => 1
  | ν :: l => pd ν * pw l

@[simp] lemma pw_nil (φ : Sm) : pw [] φ = φ := rfl
@[simp] lemma pw_cons (ν : Fin 3) (l : List (Fin 3)) (φ : Sm) : pw (ν :: l) φ = pd ν (pw l φ) := rfl

lemma pw_append (l l' : List (Fin 3)) (φ : Sm) : pw (l ++ l') φ = pw l (pw l' φ) := by
  induction l with
  | nil => rfl
  | cons ν l ih => rw [List.cons_append, pw_cons, pw_cons, ih]

/-- `iteratedFDeriv` 在坐标方向上的值。 -/
lemma iter_word (φ : Sm) : ∀ (n : ℕ) (w : Fin n → Fin 3) (x : E3),
    iteratedFDeriv ℝ n (φ : E3 → ℝ) x (fun i => ev (w i)) = (pw (List.ofFn w) φ : E3 → ℝ) x
  | 0, w, x => by simp
  | n + 1, w, x => by
    rw [iteratedFDeriv_succ_apply_left, List.ofFn_succ, pw_cons, pd_apply]
    have h1 : ((pw (List.ofFn fun i => w i.succ) φ : Sm) : E3 → ℝ) =
        fun y => iteratedFDeriv ℝ n (φ : E3 → ℝ) y (fun i => ev (w i.succ)) := by
      funext y; exact (iter_word φ n (fun i => w i.succ) y).symm
    rw [h1]
    have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ n (φ : E3 → ℝ)) x :=
      ((sm φ).differentiable_iteratedFDeriv (m := n) (by exact_mod_cast WithTop.coe_lt_top _)) x
    have h3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E3) ℝ (fun i => ev (w i.succ))).hasFDerivAt.comp x h2.hasFDerivAt
    have h4 := h3.fderiv
    have h5 : (fun y => iteratedFDeriv ℝ n (φ : E3 → ℝ) y (fun i => ev (w i.succ))) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E3) ℝ (fun i => ev (w i.succ))) ∘ iteratedFDeriv ℝ n (φ : E3 → ℝ) := rfl
    rw [h5, h4]
    rfl

lemma mlin_bd {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E3) ℝ) :
    ‖T‖ ≤ ∑ w : Fin n → Fin 3, |T fun i => ev (w i)| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun m => ?_
  have h1 : m = fun i => ∑ ν : Fin 3, m i ν • ev ν := by
    funext i; funext k
    simp [ev, Finset.sum_apply, Pi.single_apply]
  have h2 : T m = ∑ w : Fin n → Fin 3, (∏ i, m i (w i)) • T fun i => ev (w i) := by
    conv_lhs => rw [h1]
    have := T.toMultilinearMap.map_sum (fun i (ν : Fin 3) => m i ν • ev ν)
    refine Eq.trans this (Finset.sum_congr rfl fun w _ => ?_)
    exact T.toMultilinearMap.map_smul_univ (fun i => m i (w i)) fun i => ev (w i)
  rw [h2, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_smul, mul_comm, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (m i) (w i)

lemma iter_bd (φ : Sm) (n : ℕ) (x : E3) :
    ‖iteratedFDeriv ℝ n (φ : E3 → ℝ) x‖ ≤ ∑ w : Fin n → Fin 3, |(pw (List.ofFn w) φ : E3 → ℝ) x| := by
  refine (mlin_bd _).trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
  rw [iter_word]

/-! ### 紧支的场 -/

lemma pd_cpt {φ : Sm} (h : HasCompactSupport (φ : E3 → ℝ)) (ν : Fin 3) : HasCompactSupport (pd ν φ : E3 → ℝ) := by
  refine (h.fderiv (𝕜 := ℝ)).mono fun y hy => ?_
  rw [Function.mem_support, pd_apply] at hy
  exact fun h0 => hy (by rw [h0]; rfl)

lemma pw_cpt {φ : Sm} (h : HasCompactSupport (φ : E3 → ℝ)) (l : List (Fin 3)) : HasCompactSupport (pw l φ : E3 → ℝ) := by
  induction l with
  | nil => exact h
  | cons ν l ih => exact pd_cpt ih ν

/-- 沿一个坐标积分。 -/
lemma line_le {φ : Sm} (h : HasCompactSupport (φ : E3 → ℝ)) (ν : Fin 3) (x : E3) :
    ‖(φ : E3 → ℝ) x‖ₑ ≤ (∫⋯∫⁻_{ν}, fun y => ‖(pd ν φ : E3 → ℝ) y‖ₑ) x := by
  rw [lmarginal_singleton]
  have h1 : ContDiff ℝ 1 fun t : ℝ => (φ : E3 → ℝ) (Function.update x ν t) :=
    ((sm φ).of_le (by simp)).comp (contDiff_update 1 x ν)
  have h2 : HasCompactSupport fun t : ℝ => (φ : E3 → ℝ) (Function.update x ν t) :=
    h.comp_isClosedEmbedding (isClosedEmbedding_update x ν)
  have h3 := h2.enorm_le_lintegral_Ici_deriv h1 (x ν)
  rw [Function.update_eq_self] at h3
  refine h3.trans ((lintegral_mono_set (subset_univ _)).trans (le_of_eq ?_))
  rw [Measure.restrict_univ]
  refine lintegral_congr fun t => ?_
  congr 1
  have h4 : HasDerivAt (fun t : ℝ => Function.update x ν t) (Pi.single ν 1) t := hasDerivAt_update x ν t
  exact ((sm_diff φ _).hasFDerivAt.comp_hasDerivAt t h4).deriv

/-- `∂₀∂₁∂₂`。 -/
abbrev d3 : List (Fin 3) := [0, 1, 2]

/-- 紧支的光滑场的上确界。 -/
theorem sup_int {φ : Sm} (h : HasCompactSupport (φ : E3 → ℝ)) (x : E3) :
    ‖(φ : E3 → ℝ) x‖ₑ ≤ ∫⁻ y, ‖(pw d3 φ : E3 → ℝ) y‖ₑ := by
  have hm : ∀ ψ : Sm, Measurable fun y => ‖(ψ : E3 → ℝ) y‖ₑ := fun ψ => (sm_cont ψ).measurable.enorm
  have h1 := line_le h 2
  have h2 := line_le (pd_cpt h 2) 1
  have h3 := line_le (pd_cpt (pd_cpt h 2) 1) 0
  have e1 : ∀ x, ‖(φ : E3 → ℝ) x‖ₑ ≤ (∫⋯∫⁻_{2}, ∫⋯∫⁻_{1}, ∫⋯∫⁻_{0}, fun y => ‖(pw d3 φ : E3 → ℝ) y‖ₑ) x := fun x =>
    (h1 x).trans (lmarginal_mono (fun y => (h2 y).trans (lmarginal_mono (fun y => h3 y) y)) x)
  refine (e1 x).trans (le_of_eq ?_)
  rw [← lmarginal_union _ _ (hm _) (by decide), ← lmarginal_union _ _ (hm _) (by decide)]
  have e2 : ({2} ∪ {1} ∪ {0} : Finset (Fin 3)) = Finset.univ := by decide
  rw [show ({2} ∪ ({1} ∪ {0}) : Finset (Fin 3)) = Finset.univ by decide, lmarginal_univ]
  rfl

/-! ### 级数 -/

/-- 各阶导数一致可和的级数。 -/
theorem sum_sm {f : ℕ → Sm} {v : List (Fin 3) → ℕ → ℝ} (hv : ∀ l, Summable (v l)) (hf : ∀ l j x, |(pw l (f j) : E3 → ℝ) x| ≤ v l j) :
    ∃ F : Sm, ∀ l x, HasSum (fun j => (pw l (f j) : E3 → ℝ) x) ((pw l F : E3 → ℝ) x) := by
  set V : ℕ → ℕ → ℝ := fun n j => ∑ w : Fin n → Fin 3, v (List.ofFn w) j with hV
  have hVs : ∀ n, Summable (V n) := fun n => summable_sum fun w _ => hv _
  have h1 : ∀ (n j : ℕ) (x : E3), ‖iteratedFDeriv ℝ n (f j : E3 → ℝ) x‖ ≤ V n j := fun n j x =>
    (iter_bd (f j) n x).trans (Finset.sum_le_sum fun w _ => hf _ _ _)
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => ∑' j, (f j : E3 → ℝ) x :=
    contDiff_tsum (v := V) (N := (⊤ : ℕ∞)) (fun j => sm (f j)) (fun n _ => hVs n) fun n j x _ => h1 n j x
  refine ⟨⟨_, hc⟩, fun l x => ?_⟩
  have h2 : Summable fun j => (pw l (f j) : E3 → ℝ) x :=
    (hv l).of_norm_bounded fun j => by rw [Real.norm_eq_abs]; exact hf l j x
  have h3 : l = List.ofFn l.get := (List.ofFn_get l).symm
  convert h2.hasSum using 1
  rw [h3]
  rw [← iter_word]
  have h4 := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (v := V) (N := (⊤ : ℕ∞)) (f := fun j => (f j : E3 → ℝ)) (fun j => sm (f j)) (fun n _ => hVs n)
    (fun n j x _ => h1 n j x) (k := l.length) (by exact_mod_cast le_top) x
  show iteratedFDeriv ℝ l.length (fun x => ∑' j, (f j : E3 → ℝ) x) x _ = _
  rw [h4]
  have h5 : Summable fun j => iteratedFDeriv ℝ l.length (f j : E3 → ℝ) x := (hVs l.length).of_norm_bounded fun j => h1 _ j x
  have h6 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length => E3) ℝ (fun i => ev (l.get i))).hasSum h5.hasSum).tsum_eq
  refine Eq.trans h6.symm (tsum_congr fun j => ?_)
  exact iter_word (f j) l.length l.get x

end FC

end Flow

end ConformalPhi4
