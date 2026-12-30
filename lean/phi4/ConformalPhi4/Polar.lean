/-
二元光滑函数：沿直线的射流控制全部混合导数（极化恒等式），以及积分号下求导。
-/
import ConformalPhi4.JetN
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral

open Finset MeasureTheory Filter Topology

namespace ConformalPhi4

namespace Polar

open JetN

/-! ### 极化 -/

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- 符号。 -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sum_sg_pow (n : ℕ) : ∑ b : Bool, sg b ^ n = if Even n then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [sg, if_true, Bool.false_eq_true, if_false, one_pow]
  split_ifs with h
  · rw [h.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; norm_num

/-- 双射与置换。 -/
noncomputable def bijEquiv (m : ℕ) : {r : Fin m → Fin m // Function.Bijective r} ≃ Equiv.Perm (Fin m) where
  toFun r := Equiv.ofBijective r.1 r.2
  invFun σ := ⟨σ, σ.bijective⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl

/-- **极化恒等式**：对称的 `m` 重线性映射由对角线上的值决定。 -/
theorem polar {m : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) W)
    (hA : ∀ (σ : Equiv.Perm (Fin m)) v, A (v ∘ σ) = A v) (v : Fin m → V) :
    ∑ e : Fin m → Bool, (∏ i, sg (e i)) • A (fun _ => ∑ i, sg (e i) • v i) =
      ((2 : ℝ) ^ m * m.factorial) • A v := by
  classical
  have h1 : ∀ e : Fin m → Bool, A (fun _ => ∑ i, sg (e i) • v i) =
      ∑ r : Fin m → Fin m, (∏ j, sg (e (r j))) • A (v ∘ r) := by
    intro e
    rw [A.map_sum fun _ i => sg (e i) • v i]
    refine sum_congr rfl fun r _ => ?_
    exact A.map_smul_univ (fun j => sg (e (r j))) (v ∘ r)
  have h2 : ∀ r : Fin m → Fin m, ∑ e : Fin m → Bool, (∏ i, sg (e i)) * ∏ j, sg (e (r j)) =
      if Function.Bijective r then (2 : ℝ) ^ m else 0 := by
    intro r
    have h3 : ∀ e : Fin m → Bool, (∏ i, sg (e i)) * ∏ j, sg (e (r j)) =
        ∏ i, sg (e i) ^ (1 + (univ.filter fun j => r j = i).card) := by
      intro e
      have h4 : ∏ j, sg (e (r j)) = ∏ i, sg (e i) ^ (univ.filter fun j => r j = i).card := by
        rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := r) fun _ _ => mem_univ _]
        refine prod_congr rfl fun i _ => ?_
        rw [prod_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], prod_const]
      rw [h4, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by rw [pow_add, pow_one]
    simp only [h3]
    rw [← Fintype.prod_sum (fun i b => sg b ^ (1 + (univ.filter fun j => r j = i).card))]
    simp only [sum_sg_pow]
    split_ifs with hr
    · have h5 : ∀ i, (univ.filter fun j => r j = i).card = 1 := fun i => by
        obtain ⟨j, hj⟩ := hr.2 i
        rw [card_eq_one]
        refine ⟨j, ?_⟩
        ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hk => hr.1 (hk.trans hj.symm), fun hk => hk ▸ hj⟩
      simp only [h5]
      norm_num
    · have h6 : ¬ Function.Surjective r := fun h => hr (Finite.injective_iff_bijective.1
        (Finite.injective_iff_surjective.2 h))
      obtain ⟨i, hi⟩ := not_forall.1 h6
      refine prod_eq_zero (mem_univ i) ?_
      have h7 : (univ.filter fun j => r j = i).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun j _ h => hi ⟨j, h⟩
      rw [h7]; norm_num
  simp only [h1, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, h2]
  rw [← sum_filter_add_sum_filter_not univ (fun r : Fin m → Fin m => Function.Bijective r)]
  have e1 : ∑ r ∈ univ.filter (fun r : Fin m → Fin m => Function.Bijective r),
      (if Function.Bijective r then (2 : ℝ) ^ m else 0) • A (v ∘ r) =
      ∑ _r ∈ univ.filter (fun r : Fin m → Fin m => Function.Bijective r), (2 : ℝ) ^ m • A v := by
    refine sum_congr rfl fun r hr => ?_
    have h9 := (mem_filter.1 hr).2
    rw [if_pos h9]
    congr 1
    exact hA (Equiv.ofBijective r h9) v
  have e2 : ∑ r ∈ univ.filter (fun r : Fin m → Fin m => ¬ Function.Bijective r),
      (if Function.Bijective r then (2 : ℝ) ^ m else 0) • A (v ∘ r) = 0 :=
    sum_eq_zero fun r hr => by rw [if_neg (mem_filter.1 hr).2, zero_smul]
  rw [e1, e2, add_zero, sum_const]
  have h8 : (univ.filter fun r : Fin m → Fin m => Function.Bijective r).card = m.factorial := by
    rw [← Fintype.card_subtype, Fintype.card_congr (bijEquiv m), Fintype.card_perm, Fintype.card_fin]
  rw [h8, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm]

/-- 对角线上的界控制范数。 -/
theorem norm_le_of_diag {m : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) W)
    (hA : ∀ (σ : Equiv.Perm (Fin m)) v, A (v ∘ σ) = A v) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : V, ‖v‖ ≤ 1 → ‖A fun _ => v‖ ≤ m.factorial * B) : ‖A‖ ≤ (m : ℝ) ^ m * B := by
  have h0 : ∀ v : V, ‖A fun _ => v‖ ≤ m.factorial * B * ‖v‖ ^ m := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using h 0 (by simp)
      · have : A (fun _ => (0 : V)) = 0 := A.map_coord_zero ⟨0, hm⟩ rfl
        rw [this, norm_zero]; positivity
    · have h1 : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h2 := h (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne'])
      have h3 : A (fun _ => v) = ‖v‖ ^ m • A fun _ => ‖v‖⁻¹ • v := by
        have h4 := A.map_smul_univ (fun _ => ‖v‖) (fun _ => ‖v‖⁻¹ • v)
        rw [prod_const, card_univ, Fintype.card_fin] at h4
        rw [← h4]; congr 1; funext _; rw [smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
      rw [h3, norm_smul, norm_pow, norm_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
  refine A.opNorm_le_bound (by positivity) fun v => ?_
  -- 归一化
  by_cases hz : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [A.map_coord_zero i hi, norm_zero]; positivity
  have hpos : ∀ i, 0 < ‖v i‖ := fun i => norm_pos_iff.2 fun h => hz ⟨i, h⟩
  set u : Fin m → V := fun i => ‖v i‖⁻¹ • v i with hu
  have hu1 : ∀ i, ‖u i‖ = 1 := fun i => by
    rw [hu]; simp only; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos i).ne']
  have h5 : A v = (∏ i, ‖v i‖) • A u := by
    rw [← A.map_smul_univ]; congr 1; funext i
    simp only [hu]; rw [smul_smul, mul_inv_cancel₀ (hpos i).ne', one_smul]
  rw [h5, norm_smul, Real.norm_eq_abs, abs_of_pos (prod_pos fun i _ => hpos i), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => norm_nonneg _)
  have h6 := congrArg norm (polar A hA u)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h6
  have hs : ∀ b, |sg b| = 1 := fun b => by cases b <;> simp [sg]
  have h7 : ‖∑ e : Fin m → Bool, (∏ i, sg (e i)) • A (fun _ => ∑ i, sg (e i) • u i)‖ ≤
      2 ^ m * (m.factorial * B * (m : ℝ) ^ m) := by
    refine (norm_sum_le _ _).trans ?_
    have h8 : ∀ e : Fin m → Bool, ‖(∏ i, sg (e i)) • A (fun _ => ∑ i, sg (e i) • u i)‖ ≤
        m.factorial * B * (m : ℝ) ^ m := fun e => by
      rw [norm_smul, Real.norm_eq_abs, abs_prod, prod_congr rfl fun i _ => hs (e i), prod_const_one, one_mul]
      refine (h0 _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity))
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, hs, hu1, mul_one, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, le_refl]
    refine (sum_le_sum fun e _ => h8 e).trans (le_of_eq ?_)
    simp
  rw [h6] at h7
  have h9 : (0 : ℝ) < 2 ^ m * m.factorial := by positivity
  have h10 : (2 : ℝ) ^ m * m.factorial * ‖A u‖ ≤ 2 ^ m * m.factorial * ((m : ℝ) ^ m * B) := by linarith
  exact le_of_mul_le_mul_left h10 h9

end

/-! ### 高阶导数的对称性 -/

section
universe u
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `C^m` 函数的 `m` 阶导数对称。 -/
theorem symm_iter : ∀ (m : ℕ) {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W},
    ContDiff ℝ m f → ∀ (x : V) (σ : Equiv.Perm (Fin m)) (v : Fin m → V),
      iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v
  | 0, W, _, _, f, _, x, σ, v => by congr 1; funext i; exact i.elim0
  | 1, W, _, _, f, _, x, σ, v => by rw [Subsingleton.elim σ 1]; rfl
  | 2, W, _, _, f, hf, x, σ, v => by
    have h1 : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by simp)
    have h2 : ∀ w : Fin 2 → V, iteratedFDeriv ℝ 2 f x w = fderiv ℝ (fderiv ℝ f) x (w 0) (w 1) :=
      fun w => iteratedFDeriv_two_apply f x w
    rw [h2, h2]
    have h3 : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      revert σ; decide
    rcases h3 with rfl | rfl
    · rfl
    · simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact h1 _ _
  | m + 3, W, _, _, f, hf, x, σ, v => by
    -- 不动第一个
    have hl : ∀ (i j : Fin (m + 2)) (v : Fin (m + 3) → V),
        iteratedFDeriv ℝ (m + 3) f x (v ∘ Equiv.swap i.succ j.succ) = iteratedFDeriv ℝ (m + 3) f x v := by
      intro i j v
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
      have e0 : (v ∘ Equiv.swap i.succ j.succ) 0 = v 0 := by
        simp only [Function.comp]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
      have e1 : Fin.tail (v ∘ Equiv.swap i.succ j.succ) = Fin.tail v ∘ Equiv.swap i j := by
        funext k
        simp only [Fin.tail, Function.comp]
        congr 1
        exact (Fin.succ_injective _).swap_apply i j k
      rw [e0, e1]
      have h4 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 2) f) x :=
        (hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (m + 2))) x
      have h5 : ∀ w : Fin (m + 2) → V, (fderiv ℝ (iteratedFDeriv ℝ (m + 2) f) x (v 0)) w =
          fderiv ℝ (fun y => iteratedFDeriv ℝ (m + 2) f y w) x (v 0) := fun w => by
        have h6 : HasFDerivAt (fun y => iteratedFDeriv ℝ (m + 2) f y w)
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 2) => V) W w).comp
              (fderiv ℝ (iteratedFDeriv ℝ (m + 2) f) x)) x :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 2) => V) W w).hasFDerivAt.comp x h4.hasFDerivAt
        rw [h6.fderiv]; rfl
      rw [h5, h5]
      congr 2
      funext y
      exact symm_iter (m + 2) (hf.of_le (by exact_mod_cast Nat.le_succ (m + 2))) y (Equiv.swap i j) (Fin.tail v)
    -- 不动最后一个
    have hr : ∀ (i j : Fin (m + 2)) (v : Fin (m + 3) → V),
        iteratedFDeriv ℝ (m + 3) f x (v ∘ Equiv.swap i.castSucc j.castSucc) =
          iteratedFDeriv ℝ (m + 3) f x v := by
      intro i j v
      have hrr : ∀ w : Fin (m + 3) → V, iteratedFDeriv ℝ (m + 3) f x w =
          iteratedFDeriv ℝ (m + 2) (fderiv ℝ f) x (Fin.init w) (w (Fin.last (m + 2))) := fun w =>
        iteratedFDeriv_succ_apply_right w
      rw [hrr, hrr]
      have e0 : (v ∘ Equiv.swap i.castSucc j.castSucc) (Fin.last (m + 2)) = v (Fin.last (m + 2)) := by
        simp only [Function.comp]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne' (Fin.castSucc_lt_last j).ne']
      have e1 : Fin.init (v ∘ Equiv.swap i.castSucc j.castSucc) = Fin.init v ∘ Equiv.swap i j := by
        funext k
        simp only [Fin.init, Function.comp]
        congr 1
        exact (Fin.castSucc_injective _).swap_apply i j k
      rw [e0, e1]
      exact congrArg (fun T : V →L[ℝ] W => T (v (Fin.last (m + 2)))) (symm_iter (m + 2)
        (hf.fderiv_right (m := ((m + 2 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_refl (m + 3))) x
        (Equiv.swap i j) (Fin.init v))
    have hs : ∀ (i j : Fin (m + 3)) (v : Fin (m + 3) → V),
        iteratedFDeriv ℝ (m + 3) f x (v ∘ Equiv.swap i j) = iteratedFDeriv ℝ (m + 3) f x v := by
      have h0 : ∀ (j : Fin (m + 3)) (v : Fin (m + 3) → V),
          iteratedFDeriv ℝ (m + 3) f x (v ∘ Equiv.swap 0 j) = iteratedFDeriv ℝ (m + 3) f x v := by
        intro j v
        rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
        · exact hr 0 k v
        · -- 经过中间的 1
          have h7 : (Equiv.swap (0 : Fin (m + 3)) (Fin.last (m + 2))) =
              Equiv.swap (0 : Fin (m + 3)) 1 * Equiv.swap 1 (Fin.last (m + 2)) * Equiv.swap (0 : Fin (m + 3)) 1 := by
            have a1 : (0 : Fin (m + 3)) ≠ 1 := by simp [Fin.ext_iff]
            have a2 : (0 : Fin (m + 3)) ≠ Fin.last (m + 2) := by simp [Fin.ext_iff]
            have a3 : (1 : Fin (m + 3)) ≠ Fin.last (m + 2) := by simp [Fin.ext_iff]
            have := Equiv.swap_mul_swap_mul_swap (x := Fin.last (m + 2)) (y := (1 : Fin (m + 3))) (z := 0) a3.symm a2.symm
            rw [Equiv.swap_comm (1 : Fin (m + 3)) 0, Equiv.swap_comm (Fin.last (m + 2)) 1] at this
            exact this.symm
          have b1 : (1 : Fin (m + 3)) = (1 : Fin (m + 2)).castSucc := rfl
          have b2 : (1 : Fin (m + 3)) = (0 : Fin (m + 2)).succ := rfl
          have b3 : Fin.last (m + 2) = (Fin.last (m + 1)).succ := rfl
          have b0 : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := rfl
          have c1 : ∀ v : Fin (m + 3) → V, iteratedFDeriv ℝ (m + 3) f x (v ∘ Equiv.swap (0 : Fin (m + 3)) 1) =
              iteratedFDeriv ℝ (m + 3) f x v := fun v => hr 0 1 v
          have c2 : ∀ v : Fin (m + 3) → V, iteratedFDeriv ℝ (m + 3) f x (v ∘ Equiv.swap 1 (Fin.last (m + 2))) =
              iteratedFDeriv ℝ (m + 3) f x v := fun v => hl 0 (Fin.last (m + 1)) v
          rw [h7]
          have d1 : v ∘ ⇑(Equiv.swap (0 : Fin (m + 3)) 1 * Equiv.swap 1 (Fin.last (m + 2)) * Equiv.swap (0 : Fin (m + 3)) 1) =
              ((v ∘ Equiv.swap (0 : Fin (m + 3)) 1) ∘ Equiv.swap 1 (Fin.last (m + 2))) ∘ Equiv.swap (0 : Fin (m + 3)) 1 := rfl
          rw [d1, c1, c2, c1]
      intro i j v
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact h0 j v
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rw [Equiv.swap_comm]; exact h0 _ v
      · exact hl i' j' v
    -- 一般的置换
    revert v
    refine Equiv.Perm.swap_induction_on σ (fun v => rfl) fun τ i j _ ih v => ?_
    have : v ∘ ⇑(Equiv.swap i j * τ) = (v ∘ Equiv.swap i j) ∘ τ := rfl
    rw [this, ih, hs]

end

/-! ### 由直线上的射流控制 -/

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- 直线上的导数。 -/
lemma line_iter {n m : ℕ} (hm : m ≤ n) {H : V → ℂ} (hH : ContDiff ℝ n H) (p v : V) :
    iteratedDeriv m (fun s : ℝ => H (p + s • v)) 0 = iteratedFDeriv ℝ m H p fun _ => v := by
  have h1 : (fun s : ℝ => H (p + s • v)) =
      (fun q => H (p + q)) ∘ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) := by
    funext s; simp
  have h2 : ContDiff ℝ n fun q => H (p + q) := hH.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, h1,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ h2 0 (by exact_mod_cast hm)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  rw [iteratedFDeriv_comp_add_left, add_zero]
  congr 1; funext i; simp

/-- **直线上的射流控制全部导数。** -/
theorem iter_le {n m : ℕ} (hm : m ≤ n) {H : V → ℂ} (hH : ContDiff ℝ n H) {p : V} {B : ℝ}
    (h : ∀ v : V, ‖v‖ ≤ 1 → Jn n (fun s : ℝ => H (p + s • v)) 0 ≤ B) :
    ‖iteratedFDeriv ℝ m H p‖ ≤ (m : ℝ) ^ m * B := by
  have hB : 0 ≤ B := (Jn_nonneg _ _ _).trans (h 0 (by simp))
  refine norm_le_of_diag _ (fun σ v => ?_) hB fun v hv => ?_
  · exact symm_iter m (hH.of_le (by exact_mod_cast hm)) p σ v
  · rw [← line_iter hm hH]
    exact (norm_iter_le hm _ _).trans (mul_le_mul_of_nonneg_left (h v hv) (by positivity))

end

/-! ### 积分号下求导 -/

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- 含参数的导数可测。 -/
lemma meas_fderiv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : Ω → V → W}
    (hm : ∀ p, AEStronglyMeasurable (fun ω => G ω p) μ) (hd : ∀ ω, Differentiable ℝ (G ω)) (p : V) :
    AEStronglyMeasurable (fun ω => fderiv ℝ (G ω) p) μ := by
  have h1 : ∀ v, AEStronglyMeasurable (fun ω => fderiv ℝ (G ω) p v) μ := by
    intro v
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) ω => ((n : ℝ) + 1) • (G ω (p + ((n : ℝ) + 1)⁻¹ • v) - G ω p))
      (fun n => ((hm _).sub (hm _)).const_smul _) (Eventually.of_forall fun ω => ?_)
    have h2 := (hd ω p).hasFDerivAt.lim v (α := ℕ) (l := atTop) (c := fun n : ℕ => (n : ℝ) + 1) ?_
    · exact h2
    · refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  set b := Module.finBasis ℝ V with hb
  have h3 : (fun ω => fderiv ℝ (G ω) p) = fun ω => ∑ i, (ContinuousLinearMap.smulRight
      (LinearMap.toContinuousLinearMap (b.coord i)) (fderiv ℝ (G ω) p (b i))) := by
    funext ω
    ext v
    rw [_root_.sum_apply]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul]; rfl
  rw [h3]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  have h4 : Continuous fun w : W => ContinuousLinearMap.smulRight
      (LinearMap.toContinuousLinearMap (b.coord i)) w :=
    (ContinuousLinearMap.smulRightL ℝ V W (LinearMap.toContinuousLinearMap (b.coord i))).continuous
  exact h4.comp_aestronglyMeasurable (h1 (b i))

/-- **积分号下求导**：有限维参数，`n` 次连续可导。 -/
theorem contDiff_integral : ∀ (n : ℕ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Ω → V → W}, (∀ p, AEStronglyMeasurable (fun ω => G ω p) μ) → (∀ ω, ContDiff ℝ n (G ω)) →
    (∀ p₀, ∃ b : Ω → ℝ, Integrable b μ ∧ ∀ ω, ∀ p ∈ Metric.ball p₀ 1, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m (G ω) p‖ ≤ b ω) →
    ContDiff ℝ n fun p => ∫ ω, G ω p ∂μ
  | 0, W, _, _, G, hm, hd, hb => by
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun p₀ => ?_)
    obtain ⟨b, hbi, hb⟩ := hb p₀
    refine continuousAt_of_dominated (bound := b) (Eventually.of_forall hm) ?_ hbi
      (Eventually.of_forall fun ω => (hd ω).continuous.continuousAt)
    filter_upwards [Metric.ball_mem_nhds p₀ one_pos] with p hp
    exact Eventually.of_forall fun ω => by simpa using hb ω p hp 0 le_rfl
  | n + 1, W, _, _, G, hm, hd, hb => by
    have hdf : ∀ ω, Differentiable ℝ (G ω) := fun ω => (hd ω).differentiable (by simp)
    have hm' := meas_fderiv hm hdf
    have h1 : ∀ p₀, HasFDerivAt (fun p => ∫ ω, G ω p ∂μ) (∫ ω, fderiv ℝ (G ω) p₀ ∂μ) p₀ := by
      intro p₀
      obtain ⟨b, hbi, hb⟩ := hb p₀
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun p ω => G ω p)
        (F' := fun p ω => fderiv ℝ (G ω) p) (bound := b) (Metric.ball_mem_nhds p₀ one_pos)
        (Eventually.of_forall hm) ?_ (hm' p₀) (Eventually.of_forall fun ω p hp => ?_) hbi
        (Eventually.of_forall fun ω p _ => (hdf ω p).hasFDerivAt)
      · exact hbi.mono' (hm p₀) (Eventually.of_forall fun ω => by
          simpa using hb ω p₀ (Metric.mem_ball_self one_pos) 0 (Nat.zero_le _))
      · have := hb ω p hp 1 (by omega)
        rwa [norm_iteratedFDeriv_one] at this
    have h2 : fderiv ℝ (fun p => ∫ ω, G ω p ∂μ) = fun p => ∫ ω, fderiv ℝ (G ω) p ∂μ :=
      funext fun p => (h1 p).fderiv
    refine (contDiff_succ_iff_fderiv (n := (n : WithTop ℕ∞))).2 ⟨fun p => (h1 p).differentiableAt, by simp, ?_⟩
    rw [h2]
    refine contDiff_integral n hm' (fun ω => (hd ω).fderiv_right (by norm_cast)) fun p₀ => ?_
    obtain ⟨b, hbi, hb⟩ := hb p₀
    refine ⟨b, hbi, fun ω p hp m hmn => ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hb ω p hp (m + 1) (by omega)

end

end Polar

end ConformalPhi4
