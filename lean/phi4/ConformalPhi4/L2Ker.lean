/-
取值于 `L²(P, ν)` 的核。

`S : P → Sm` 是一族光滑函数，各阶导数由 `L²` 函数控制，则 `x ↦ S(·)(x) ∈ L²(P)` 是光滑的，导数可以在里面求。
-/
import ConformalPhi4.GaussField
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.l2Space

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

/-- 函数值的差由一阶偏导数控制。 -/
lemma lip_pd (φ : Sm) {M : ℝ} (hM : ∀ ν y, |(pd ν φ : E3 → ℝ) y| ≤ M) (x y : E3) :
    |(φ : E3 → ℝ) y - (φ : E3 → ℝ) x| ≤ 3 * M * ‖y - x‖ := by
  have h1 : ∀ z, ‖fderiv ℝ (φ : E3 → ℝ) z‖ ≤ 3 * M := fun z => by
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 z)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h2 : v = ∑ ν : Fin 3, v ν • ev ν := by funext k; simp [ev, Finset.sum_apply, Pi.single_apply]
    have h3 : fderiv ℝ (φ : E3 → ℝ) z v = ∑ ν : Fin 3, v ν * (pd ν φ : E3 → ℝ) z := by
      conv_lhs => rw [h2]
      rw [map_sum]; exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, smul_eq_mul]; rfl
    rw [h3]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ν : Fin 3, ‖v ν * (pd ν φ : E3 → ℝ) z‖ ≤ ∑ _ν : Fin 3, ‖v‖ * M := Finset.sum_le_sum fun ν _ => by
          rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm v ν) (hM ν z) (norm_nonneg _) (norm_nonneg _)
      _ = 3 * M * ‖v‖ := by simp; ring
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (f := (φ : E3 → ℝ)) (fun z _ => sm_diff φ z)
    (fun z _ => h1 z) convex_univ (mem_univ x) (mem_univ y)
  simpa using this

/-- 二阶 Taylor 公式的余项。 -/
lemma tay (φ : Sm) {M : ℝ} (hM : ∀ ν ν' y, |(pd ν' (pd ν φ) : E3 → ℝ) y| ≤ M) (x h : E3) :
    |(φ : E3 → ℝ) (x + h) - (φ : E3 → ℝ) x - ∑ ν, h ν * (pd ν φ : E3 → ℝ) x| ≤ 9 * M * ‖h‖ ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 x)
  have e1 : ∀ (z v : E3), fderiv ℝ (φ : E3 → ℝ) z v = ∑ ν : Fin 3, v ν * (pd ν φ : E3 → ℝ) z := fun z v => by
    have h2 : v = ∑ ν : Fin 3, v ν • ev ν := by funext k; simp [ev, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h2]
    rw [map_sum]; exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, smul_eq_mul]; rfl
  have h1 : ∀ z ∈ Metric.closedBall x ‖h‖, ‖fderiv ℝ (φ : E3 → ℝ) z - fderiv ℝ (φ : E3 → ℝ) x‖ ≤ 9 * M * ‖h‖ := fun z hz => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.sub_apply, e1, e1, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ν : Fin 3, ‖v ν * (pd ν φ : E3 → ℝ) z - v ν * (pd ν φ : E3 → ℝ) x‖ ≤ ∑ _ν : Fin 3, ‖v‖ * (3 * M * ‖h‖) :=
          Finset.sum_le_sum fun ν _ => by
            rw [← mul_sub, norm_mul]
            refine mul_le_mul (norm_le_pi_norm v ν) ((lip_pd (pd ν φ) (fun ν' y => hM ν ν' y) x z).trans ?_) (norm_nonneg _) (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left (by rwa [Metric.mem_closedBall, dist_eq_norm] at hz) (by positivity)
      _ = 9 * M * ‖h‖ * ‖v‖ := by simp; ring
  have h2 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := Metric.closedBall x ‖h‖)
    (f := fun z => (φ : E3 → ℝ) z - fderiv ℝ (φ : E3 → ℝ) x z) (f' := fun z => fderiv ℝ (φ : E3 → ℝ) z - fderiv ℝ (φ : E3 → ℝ) x)
    (fun z _ => ((sm_diff φ z).hasFDerivAt.sub (fderiv ℝ (φ : E3 → ℝ) x).hasFDerivAt).hasFDerivWithinAt) h1
    (convex_closedBall x ‖h‖) (Metric.mem_closedBall_self (norm_nonneg _)) (y := x + h) (by simp [Metric.mem_closedBall, dist_eq_norm])
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h2
  have e2 : (φ : E3 → ℝ) (x + h) - (φ : E3 → ℝ) x - ∑ ν, h ν * (pd ν φ : E3 → ℝ) x =
      (φ : E3 → ℝ) (x + h) - fderiv ℝ (φ : E3 → ℝ) x (x + h) - ((φ : E3 → ℝ) x - fderiv ℝ (φ : E3 → ℝ) x x) := by
    rw [map_add, e1 x h]; ring
  rw [e2]
  calc _ ≤ _ := h2
    _ = _ := by ring

section L2

variable {P : Type*} [MeasurableSpace P] {ν : Measure P}

/-- 各阶导数由 `L²` 函数控制的一族光滑函数。 -/
structure Dm (ν : Measure P) (S : P → Sm) (g : List (Fin 3) → P → ℝ) : Prop where
  meas : ∀ l x, Measurable fun p => (pw l (S p) : E3 → ℝ) x
  dom : ∀ l, MemLp (g l) 2 ν
  bd : ∀ l p x, |(pw l (S p) : E3 → ℝ) x| ≤ g l p

variable {S : P → Sm} {g : List (Fin 3) → P → ℝ} (h : Dm ν S g)

include h

lemma Dm.mem (l : List (Fin 3)) (x : E3) : MemLp (fun p => (pw l (S p) : E3 → ℝ) x) 2 ν :=
  (h.dom l).mono (h.meas l x).aestronglyMeasurable (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (h.bd l p x).trans (le_abs_self _))

/-- `x ↦ ∂^l S(·)(x)`，取值于 `L²`。 -/
noncomputable def Dm.L (l : List (Fin 3)) (x : E3) : Lp ℝ 2 ν := (h.mem l x).toLp

lemma Dm.L_norm_le (l : List (Fin 3)) (x : E3) : ‖h.L l x‖ ≤ ‖(h.dom l).toLp‖ :=
  Lp.norm_le_norm_of_ae_le (by
    filter_upwards [(h.mem l x).coeFn_toLp, (h.dom l).coeFn_toLp] with p h1 h2
    rw [Dm.L, h1, h2, Real.norm_eq_abs, Real.norm_eq_abs]; exact (h.bd l p x).trans (le_abs_self _))

/-- 导数。 -/
noncomputable def Dm.L' (l : List (Fin 3)) (x : E3) : E3 →L[ℝ] Lp ℝ 2 ν :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).smulRight (h.L (i :: l) x)

lemma Dm.L'_apply (l : List (Fin 3)) (x v : E3) : h.L' l x v = ∑ i, v i • h.L (i :: l) x := by
  simp [Dm.L', ContinuousLinearMap.sum_apply]

lemma Dm.L_ae (l : List (Fin 3)) (x : E3) : (h.L l x : P → ℝ) =ᵐ[ν] fun p => (pw l (S p) : E3 → ℝ) x := (h.mem l x).coeFn_toLp

lemma Dm.L'_ae (l : List (Fin 3)) (x v : E3) :
    (h.L' l x v : P → ℝ) =ᵐ[ν] fun p => ∑ i, v i * (pw (i :: l) (S p) : E3 → ℝ) x := by
  rw [Dm.L'_apply]
  have k1 : ∀ᵐ p ∂ν, ∀ i : Fin 3, (h.L (i :: l) x : P → ℝ) p = (pw (i :: l) (S p) : E3 → ℝ) x :=
    ae_all_iff.2 fun i => h.L_ae _ _
  have k2 : ∀ᵐ p ∂ν, ∀ i : Fin 3, ((v i • h.L (i :: l) x : Lp ℝ 2 ν) : P → ℝ) p = v i * (h.L (i :: l) x : P → ℝ) p :=
    ae_all_iff.2 fun i => Lp.coeFn_smul (v i) (h.L (i :: l) x)
  have k3 := Lp.coeFn_finsetSum Finset.univ fun i : Fin 3 => v i • h.L (i :: l) x
  filter_upwards [k3, k1, k2] with p a1 a3 a4
  rw [a1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [a4, a3]

/-- 二阶导数的控制函数。 -/
noncomputable def G2 (g : List (Fin 3) → P → ℝ) (l : List (Fin 3)) (p : P) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, g (j :: i :: l) p

lemma Dm.G2_mem (l : List (Fin 3)) : MemLp (G2 g l) 2 ν :=
  memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => h.dom _

lemma Dm.G2_ge (l : List (Fin 3)) (i j : Fin 3) (p : P) (y : E3) : |(pd j (pd i (pw l (S p))) : E3 → ℝ) y| ≤ G2 g l p := by
  have hg0 : ∀ l p, 0 ≤ g l p := fun l p => (abs_nonneg _).trans (h.bd l p 0)
  refine (h.bd (j :: i :: l) p y).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin 3 => ∑ j : Fin 3, g (j :: i :: l) p) (fun i _ => Finset.sum_nonneg fun j _ => hg0 _ _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j : Fin 3 => g (j :: i :: l) p) (fun j _ => hg0 _ _) (Finset.mem_univ j)

lemma Dm.diff_bd (l : List (Fin 3)) (x v : E3) :
    ‖h.L l (x + v) - h.L l x - h.L' l x v‖ ≤ 9 * ‖v‖ ^ 2 * ‖(h.G2_mem l).toLp‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  have a1 := Lp.coeFn_sub (h.L l (x + v) - h.L l x) (h.L' l x v)
  have a2 := Lp.coeFn_sub (h.L l (x + v)) (h.L l x)
  filter_upwards [a1, a2, h.L_ae l (x + v), h.L_ae l x, h.L'_ae l x v, (h.G2_mem l).coeFn_toLp] with p b1 b2 b3 b4 b5 b6
  rw [b1, Pi.sub_apply, b2, Pi.sub_apply, b3, b4, b5, b6, Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 := tay (pw l (S p)) (fun i j y => h.G2_ge l i j p y) x v
  refine h3.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (le_abs_self (G2 g l p)) (by positivity)))

lemma Dm.diff (l : List (Fin 3)) (x : E3) : HasFDerivAt (h.L l) (h.L' l x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound (9 * ‖(h.G2_mem l).toLp‖) (Eventually.of_forall fun v => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (h.diff_bd l x v).trans (le_of_eq (by ring))

lemma Dm.contDiff_n : ∀ (n : ℕ) (l : List (Fin 3)), ContDiff ℝ n (h.L l)
  | 0, l => by
    rw [Nat.cast_zero, contDiff_zero]
    exact (fun x => (h.diff l x).continuousAt : ∀ x, ContinuousAt _ x) |> continuous_iff_continuousAt.2
  | n + 1, l => by
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨h.L' l, ?_, fun x => h.diff l x⟩
    unfold Dm.L'
    exact ContDiff.sum fun i _ => contDiff_const.smulRight (Dm.contDiff_n n (i :: l))

/-- **`L²` 值的核。** -/
noncomputable def Dm.ker {R : Set E3} (hR : IsCompact R) (hs : ∀ p x, x ∉ R → (S p : E3 → ℝ) x = 0) : Kr (Lp ℝ 2 ν) where
  k := h.L []
  smo := contDiff_infty.2 fun n => h.contDiff_n n []
  cpt := HasCompactSupport.intro hR fun x hx => by
    rw [Dm.L]
    have : (fun p => (pw [] (S p) : E3 → ℝ) x) = fun _ => 0 := funext fun p => hs p x hx
    rw [MemLp.toLp_congr (h.mem [] x) (MemLp.zero' : MemLp (fun _ : P => (0 : ℝ)) 2 ν) (ae_of_all _ fun p => congrFun this p)]
    exact MemLp.toLp_zero _

lemma Dm.ker_Dw {R : Set E3} (hR : IsCompact R) (hs : ∀ p x, x ∉ R → (S p : E3 → ℝ) x = 0) (l : List (Fin 3)) :
    ((h.ker hR hs).Dw l).k = h.L l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    show fderiv ℝ ((h.ker hR hs).Dw l).k x (ev i) = _
    rw [ih, (h.diff l x).fderiv, Dm.L'_apply]
    simp [ev, Pi.single_apply]

end L2

/-! ### Parseval 框架 -/

/-- 可分的 Hilbert 空间有 Parseval 框架。 -/
theorem ex_frame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] : ∃ b : ℕ → H, ∀ v, HasSum (fun n => ⟪b n, v⟫ ^ 2) (‖v‖ ^ 2) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ H
  have hc : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint (s := fun i : w => Metric.ball (b i) (1 / 2)) (fun i j hij => ?_)
      (fun i => Metric.isOpen_ball) fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩
    refine Metric.ball_disjoint_ball ?_
    have h1 : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]; norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  have := Encodable.ofCountable w
  refine ⟨fun n => ((Encodable.decode₂ w n).map b).getD 0, fun v => ?_⟩
  have h1 : HasSum (fun i : w => ⟪b i, v⟫ ^ 2) (‖v‖ ^ 2) := by
    have := b.hasSum_inner_mul_inner v v
    rw [real_inner_self_eq_norm_sq] at this
    refine this.congr_fun fun i => ?_
    rw [real_inner_comm v (b i), sq]
  have h2 := (Function.Injective.hasSum_iff (Encodable.encode_injective (α := w)) (f := fun n => ⟪((Encodable.decode₂ w n).map b).getD 0, v⟫ ^ 2)
    (a := ‖v‖ ^ 2) fun n hn => ?_).1 ?_
  · exact h2
  · rcases h3 : Encodable.decode₂ w n with _ | i
    · simp
    · exact absurd ⟨i, Encodable.mem_decode₂.1 h3⟩ hn
  · refine h1.congr_fun fun i => ?_
    simp [Encodable.encodek₂]

end FC

end Flow

end ConformalPhi4
