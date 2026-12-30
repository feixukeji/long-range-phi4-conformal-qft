import ConformalPhi4.UV.Order
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! 附录 A，B6：沿射线从最高阶向下估计各混合方向导数。 -/

namespace ConformalPhi4.BMS.Order

open Flow Flow.FC Tiling
open scoped ENNReal

section Line

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → ℂ} {p : Seminorm ℝ V} {n j : ℕ}

private theorem line_deriv (hf : ContDiff ℝ n f) (hj : j < n) (x : V)
    (v : Fin j → V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (s • x) v)
      (iteratedFDeriv ℝ (j + 1) f (t • x) (Fin.cons x v)) t := by
  have hd := hf.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast hj) (t • x)
  have hx : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V) ℂ v
  rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  exact ev.hasFDerivAt.comp_hasDerivAt t (hd.hasFDerivAt.comp_hasDerivAt t hx)

/-- 用指数函数比较加权方向值的范数。允许 `b = 0`。 -/
private theorem exp_compare {g g' : ℝ → ℂ} {a b d : ℝ} (ha : 0 ≤ a)
    (hg : ∀ t, HasDerivAt g (g' t) t) (h₀ : a * ‖g 0‖ ≤ b)
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, a * ‖g' t‖ ≤ b * Real.exp (t * d) * d)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a * ‖g t‖ ≤ b * Real.exp (t * d) := by
  have hd (u : ℝ) : HasDerivAt (fun s => b * Real.exp (s * d))
      (b * Real.exp (u * d) * d) u := by
    simpa only [one_mul, mul_assoc] using ((hasDerivAt_id' u).mul_const d).exp.const_mul b
  have hg' (u : ℝ) : HasDerivAt (a • g) (a • g' u) u := (hg u).const_smul a
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := a • g) (f' := fun u => a • g' u) (a := 0) (b := 1)
    (fun u _ => (hg' u).continuousAt.continuousWithinAt)
    (fun u _ => (hg' u).hasDerivWithinAt) (by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha, zero_mul, Real.exp_zero,
        mul_one] using h₀) hd (fun u hu => by
      rw [norm_smul, Real.norm_of_nonneg ha]
      exact h₁ u ⟨hu.1, hu.2.le⟩) ht
  simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha] using h

/-- 将新增的首方向归一化；只除以给定的正上界 `R`，允许 `p x = 0`。 -/
private theorem head_scale (x : V) (v : Fin j → V) (y : V) {R : ℝ} (hR : 0 < R) :
    ‖iteratedFDeriv ℝ (j + 1) f y (Fin.cons x v)‖ =
      R * ‖iteratedFDeriv ℝ (j + 1) f y (Fin.cons (R⁻¹ • x) v)‖ := by
  simp only [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons, map_smul,
    smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le,
    mul_inv_cancel_left₀ hR.ne']

private theorem line_step (hf : ContDiff ℝ n f) (hj : j < n) {x : V} {h C d b b' : ℝ}
    (hh : 0 < h) (hC : 0 < C) (hd : 0 < d) (hx : p x ≤ C * h * d)
    (hb : ((j : ℝ) + 1) * C * b' ≤ b)
    (h₀ : ∀ v : Fin j → V, (∀ i, p (v i) ≤ 1) →
      h ^ j / j.factorial * ‖iteratedFDeriv ℝ j f 0 v‖ ≤ b)
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : Fin (j + 1) → V, (∀ i, p (w i) ≤ 1) →
      h ^ (j + 1) / (j + 1).factorial * ‖iteratedFDeriv ℝ (j + 1) f (t • x) w‖ ≤
        b' * Real.exp (t * d)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Fin j → V, (∀ i, p (v i) ≤ 1) →
      h ^ j / j.factorial * ‖iteratedFDeriv ℝ j f (t • x) v‖ ≤ b * Real.exp (t * d) := by
  intro t ht v hv
  refine exp_compare (by positivity) (line_deriv hf hj x v)
    (by simpa only [zero_smul] using h₀ v hv) ?_ t ht
  intro u hu
  let R := C * h * d
  have hR : 0 < R := by unfold R; positivity
  let w : Fin (j + 1) → V := Fin.cons (R⁻¹ • x) v
  have hw (i) : p (w i) ≤ 1 := by
    cases i using Fin.cases
    · rw [show w 0 = R⁻¹ • x from Fin.cons_zero .., map_smul_eq_mul,
        Real.norm_of_nonneg (inv_pos.mpr hR).le, inv_mul_le_iff₀ hR, mul_one]
      exact hx
    · simpa only [w, Fin.cons_succ] using hv _
  rw [head_scale x v _ hR]
  let z := ‖iteratedFDeriv ℝ (j + 1) f (u • x) w‖
  calc
    _ = ((j : ℝ) + 1) * C * (h ^ (j + 1) / (j + 1).factorial * z) * d := by
      change h ^ j / (j.factorial : ℝ) * (C * h * d * z) = _
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
    _ ≤ ((j : ℝ) + 1) * C * (b' * Real.exp (u * d)) * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁ u hu w hw) (by positivity)) hd.le
    _ ≤ _ := by
      rw [← mul_assoc _ b']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) hd.le

/-- 各阶的系数取 `B^(n-j)`。以 `1+E` 为指数增长率，下降一步只需吸收
`(j+1)C`，不必除以 `E` 或 `s`。 -/
private theorem line_bound (hf : ContDiff ℝ n f) {x : V} {h C E s B : ℝ}
    (hh : 0 < h) (hC : 0 < C) (hE : 0 ≤ E) (hs : 0 ≤ s)
    (hx : p x ≤ C * h * (1 + E)) (hB : 1 ≤ B) (hBC : (n : ℝ) * C ≤ B)
    (h₀ : ∀ j ≤ n, ∀ v : Fin j → V, (∀ i, p (v i) ≤ 1) →
      h ^ j / j.factorial * ‖iteratedFDeriv ℝ j f 0 v‖ ≤ s)
    (hₙ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Fin n → V, (∀ i, p (v i) ≤ 1) →
      h ^ n / n.factorial * ‖iteratedFDeriv ℝ n f (t • x) v‖ ≤ s * Real.exp (t * E)) :
    ∀ j ≤ n, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Fin j → V, (∀ i, p (v i) ≤ 1) →
      h ^ j / j.factorial * ‖iteratedFDeriv ℝ j f (t • x) v‖ ≤
        B ^ (n - j) * s * Real.exp (t * (1 + E)) := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro t ht v hv
    rw [Nat.sub_self, pow_zero, one_mul]
    exact (hₙ t ht v hv).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ht.1)) hs)
  | of_succ j hj ih =>
    refine line_step hf hj hh hC (by positivity) hx ?_ ?_ ih
    · have hle : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n from hj)
      rw [← mul_assoc, show n - j = n - (j + 1) + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hle hC.le).trans hBC) (pow_nonneg (zero_le_one.trans hB) _)) hs
    · intro v hv
      exact (h₀ j hj.le v hv).trans (le_mul_of_one_le_left hs (one_le_pow₀ hB))

end Line

section Jet

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {n j : ℕ} {h : ℝ}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

private theorem eval_le_jet (f : V → ℂ) (x : V) (hh : 0 < h) (hj : j ≤ n)
    (v : Fin j → V) (hv : ∀ i, q (v i) ≤ 1) :
    ENNReal.ofReal (h ^ j / j.factorial * ‖iteratedFDeriv ℝ j f x v‖) ≤ fieldJet n h f x := by
  have he : ENNReal.ofReal ‖iteratedFDeriv ℝ j f x v‖ ≤ sharp q (iteratedFDeriv ℝ j f x) :=
    le_iSup (fun w : Fin j → {u : V // q u ≤ 1} =>
      ENNReal.ofReal ‖iteratedFDeriv ℝ j f x (fun i => (w i).val)‖) (fun i => ⟨v i, hv i⟩)
  rw [ENNReal.ofReal_mul (by positivity)]
  exact (mul_le_mul_of_nonneg_left he zero_le).trans (Finset.single_le_sum
    (f := fun k => ENNReal.ofReal (h ^ k / k.factorial) * sharp q (iteratedFDeriv ℝ k f x))
    (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- 最高阶方向值可以精确换半径，不要求 `h ≤ H`。 -/
private theorem eval_le_scaled_top (f : V → ℂ) (x : V) {H : ℝ} (hh : 0 < h) (hH : 0 < H)
    (v : Fin n → V) (hv : ∀ i, q (v i) ≤ 1) :
    ENNReal.ofReal (h ^ n / n.factorial * ‖iteratedFDeriv ℝ n f x v‖) ≤
      ENNReal.ofReal ((h / H) ^ n) * fieldJet n H f x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (eval_le_jet f x hH (le_refl n) v hv) zero_le)
  rw [← ENNReal.ofReal_mul (by positivity), div_pow]
  apply le_of_eq
  congr 1
  field_simp

private theorem jet_of_eval (f : V → ℂ) (x : V) (hh : 0 < h) {a : ℝ}
    (hb : ∀ j ≤ n, ∀ v : Fin j → V, (∀ i, q (v i) ≤ 1) →
      h ^ j / j.factorial * ‖iteratedFDeriv ℝ j f x v‖ ≤ a) :
    fieldJet n h f x ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * a) := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (n + 1), ENNReal.ofReal a := by
      unfold fieldJet
      refine Finset.sum_le_sum fun j hj => ?_
      rw [sharp, ENNReal.mul_iSup]
      refine iSup_le fun v => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        (fun i => (v i).val) (fun i => (v i).property))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]

end Jet

/-- B6 两个 Taylor 估计共用的逐方向界。 -/
theorem taylor_jet (n : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (K : Activity n σ hσ X)
      (φ : Field σ hσ X) (h H E : ℝ) (S : ℝ≥0∞),
      0 < h → 0 < H → 0 ≤ E → S ≠ ⊤ →
      directionNorm σ hσ X φ ≤ C * h * (1 + E) → zeroFieldNorm n h K ≤ S →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((h / H) ^ n) * fieldJet n H K (t • φ) ≤
        ENNReal.ofReal (Real.exp (t * E)) * S) →
      fieldJet n h K φ ≤ ENNReal.ofReal (A * Real.exp E) * S := by
  let B := 1 + (n : ℝ) * C
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hBC : (n : ℝ) * C ≤ B := le_add_of_nonneg_left zero_le_one
  have hBp := zero_lt_one.trans_le hB
  refine ⟨((n + 1 : ℕ) : ℝ) * B ^ n * Real.exp 1, by positivity, ?_⟩
  intro σ hσ X K φ h H E S hh hH hE hS hφ h₀ hₙ
  have hs := ENNReal.toReal_nonneg (a := S)
  have hb := line_bound K.smooth hh hC hE hs hφ hB hBC
    (fun j hj v hv => (ENNReal.ofReal_le_iff_le_toReal hS).mp
      ((eval_le_jet K 0 hh hj v hv).trans h₀))
    (fun t ht v hv => by
      have hu := (eval_le_scaled_top K (t • φ) hh hH v hv).trans (hₙ t ht)
      have he := (ENNReal.ofReal_le_iff_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)).mp hu
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at he
      exact he.trans_eq (mul_comm _ _))
  refine le_trans (jet_of_eval (n := n) K φ hh (a := B ^ n * S.toReal * Real.exp (1 + E)) ?_) ?_
  · intro j hj v hv
    have he := hb j hj 1 (Set.right_mem_Icc.mpr zero_le_one) v hv
    rw [one_smul, one_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hB (Nat.sub_le n j)) hs) (Real.exp_pos _).le)
  · conv_rhs => rw [← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_mul (by positivity)]
    rw [Real.exp_add]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end ConformalPhi4.BMS.Order
