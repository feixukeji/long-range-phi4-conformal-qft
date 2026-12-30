/-
六阶 Taylor 估计（引理 9.7 的解析核心）。

偶的泛函 `a` 在 `φ = 0` 处对方向 `1`、`(1, 1)`、`(1, x_μ)`、`(1, 1, 1, 1)` 的导数为零时，把场换成
`f = α·1 + ∑ β_μ x_μ + r`，`|α| ≤ λ`、线性部分 `≤ λδ`、余项 `≤ λδ²`，范数缩小 `λ²δ²` 倍（`λ² ≤ δ`）。
取 `λ = L^{-Δ}`、`δ ∼ L⁻¹` 就是 `L^{-2Δ-2} = L^{-(7-ε)/2}`。
-/
import ConformalPhi4.Model

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK JetN

namespace Fld

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

/-- 两个方向张成的平面。 -/
noncomputable def pl (u v : 𝔽) : ℝ × ℝ →ₗ[ℝ] 𝔽 :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v

lemma pl_apply (u v : 𝔽) (q : ℝ × ℝ) : pl u v q = q.1 • u + q.2 • v := by
  simp [pl]

/-- `a` 在平面上的限制。 -/
noncomputable def Pf (a : 𝔽 → ℝ) (u v : 𝔽) (q : ℝ × ℝ) : ℂ := ((a (pl u v q) : ℝ) : ℂ)

/-- 零点处沿 `v` 的 `j` 阶导数。 -/
noncomputable def Dj (j : ℕ) (a : 𝔽 → ℝ) (v : 𝔽) : ℂ :=
  iteratedDeriv j (fun s : ℝ => ((a (s • v) : ℝ) : ℂ)) 0

/-- 二阶导数的极化，等于 `2 D²a(0; u, v)`。 -/
noncomputable def Bq (a : 𝔽 → ℝ) (u v : 𝔽) : ℂ := Dj 2 a (u + v) - Dj 2 a u - Dj 2 a v

variable {X : Finset Blk} {a : 𝔽 → ℝ}

lemma Nice.pf (ha : F.Nice X a) (u v : 𝔽) : ContDiff ℝ nj (Pf a u v) := by
  have h := ha.sm 0 (pl u v)
  simp only [zero_add] at h
  exact h

lemma Dj_pl (ha : F.Nice X a) (u v : 𝔽) {j : ℕ} (hj : j ≤ nj) (q : ℝ × ℝ) :
    Dj j a (pl u v q) = iteratedFDeriv ℝ j (Pf a u v) 0 fun _ => q := by
  rw [← Polar.line_iter hj (ha.pf u v), Dj]
  congr 1; funext s
  rw [Pf, zero_add, map_smul]

lemma Nice.line0 (ha : F.Nice X a) (v : 𝔽) (t : ℝ) : D2at (fun s : ℝ => ((a (s • v) : ℝ) : ℂ)) t := by
  have h := ha.d2 0 v t
  simpa only [zero_add] using h

lemma Dj_smul (ha : F.Nice X a) {j : ℕ} (hj : j ≤ nj) (c : ℝ) (v : 𝔽) :
    Dj j a (c • v) = (c : ℂ) ^ j * Dj j a v := by
  have h := Dj_pl ha v 0 hj (c, 0)
  have h' := Dj_pl ha v 0 hj (1, 0)
  rw [pl_apply] at h h'
  simp only [smul_zero, add_zero, one_smul] at h h'
  rw [h, h']
  have e : (fun _ : Fin j => ((c, 0) : ℝ × ℝ)) = fun i => (fun _ : Fin j => c) i • ((1, 0) : ℝ × ℝ) := by
    funext i; simp
  rw [e, ContinuousMultilinearMap.map_smul_univ]
  simp [Finset.prod_const, Complex.real_smul]

/-- 对角导数的界。 -/
lemma Dj_le (ha : F.Nice X a) {B : ℝ}
    (hB : ∀ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ => ((a (s • f) : ℝ) : ℂ)) 0 ≤ B) {j : ℕ} (hj : j ≤ nj)
    {v : 𝔽} {μ : ℝ} (hμ : 0 < μ) (hv : ∀ x ∈ X, F.p x v ≤ μ) :
    ‖Dj j a v‖ ≤ μ ^ j * (j.factorial * B) := by
  have h1 : v = μ • (μ⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  rw [h1, Dj_smul ha hj, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_iter_le hj _ _).trans (mul_le_mul_of_nonneg_left (hB _ fun x hx => ?_) (by positivity))
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hμ), inv_mul_le_one₀ hμ]
  exact hv x hx

/-- 二阶导数是二次型（在每个平面上）。 -/
lemma Dj2_quad (ha : F.Nice X a) (u v : 𝔽) :
    ∃ c₁ c₂ c₃ : ℂ, ∀ s t : ℝ, Dj 2 a (s • u + t • v) = s ^ 2 * c₁ + s * t * c₂ + t ^ 2 * c₃ := by
  set A := fderiv ℝ (fderiv ℝ (Pf a u v)) 0 with hA
  refine ⟨A (1, 0) (1, 0), A (1, 0) (0, 1) + A (0, 1) (1, 0), A (0, 1) (0, 1), fun s t => ?_⟩
  have h := Dj_pl ha u v (j := 2) (by norm_num [nj]) (s, t)
  rw [pl_apply, iteratedFDeriv_two_apply] at h
  rw [h]
  have e : ((s, t) : ℝ × ℝ) = s • (1, 0) + t • (0, 1) := by simp
  rw [← hA]
  simp only [e, map_add, map_smul, add_apply, smul_apply,
    Complex.real_smul]
  ring

lemma Bq_smul (ha : F.Nice X a) (u v : 𝔽) (s t : ℝ) : Bq a (s • u) (t • v) = s * t * Bq a u v := by
  obtain ⟨c₁, c₂, c₃, h⟩ := Dj2_quad ha u v
  have h1 := h s t; have h2 := h s 0; have h3 := h 0 t
  have h4 := h 1 1; have h5 := h 1 0; have h6 := h 0 1
  simp only [zero_smul, add_zero, zero_add, one_smul] at h1 h2 h3 h4 h5 h6
  rw [Bq, Bq, h1, h2, h3, h4, h5, h6]
  push_cast; ring

lemma Dj2_add (ha : F.Nice X a) (s : ℝ) (u v : 𝔽) :
    Dj 2 a (s • u + v) = s ^ 2 * Dj 2 a u + s * Bq a u v + Dj 2 a v := by
  obtain ⟨c₁, c₂, c₃, h⟩ := Dj2_quad ha u v
  have h1 := h s 1; have h4 := h 1 1; have h5 := h 1 0; have h6 := h 0 1
  simp only [zero_smul, add_zero, zero_add, one_smul] at h1 h4 h5 h6
  rw [Bq, h1, h4, h5, h6]
  push_cast; ring

/-- 平行四边形恒等式。 -/
lemma Dj2_par (ha : F.Nice X a) (u v : 𝔽) :
    Dj 2 a (u + v) + Dj 2 a (u - v) = 2 * Dj 2 a u + 2 * Dj 2 a v := by
  obtain ⟨c₁, c₂, c₃, h⟩ := Dj2_quad ha u v
  have h1 := h 1 (-1); have h4 := h 1 1; have h5 := h 1 0; have h6 := h 0 1
  simp only [zero_smul, add_zero, zero_add, one_smul, neg_smul] at h1 h4 h5 h6
  rw [sub_eq_add_neg, h1, h4, h5, h6]
  push_cast; ring

/-- 极化对第二个变元可加（由平行四边形恒等式）。 -/
lemma Bq_add (ha : F.Nice X a) (u v w : 𝔽) : Bq a u (v + w) = Bq a u v + Bq a u w := by
  have h1 := Dj2_par ha (u + w) v
  have h2 := Dj2_par ha (v + w) u
  have h3 := Dj2_par ha w (u - v)
  have h4 := Dj2_par ha u v
  have e1 : u + w + v = u + (v + w) := by abel
  have e2 : v + w + u = u + (v + w) := by abel
  have e3 : u + w - v = w + (u - v) := by abel
  have e4 : v + w - u = w - (u - v) := by abel
  rw [e1, e3] at h1; rw [e2, e4] at h2
  simp only [Bq]
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2 - (1 / 2 : ℂ) * h3 - h4

lemma Bq_zero (ha : F.Nice X a) (u : 𝔽) : Bq a u 0 = 0 := by
  have := Bq_smul ha u 0 1 0
  simpa using this

lemma Bq_sum (ha : F.Nice X a) (u : 𝔽) {β : Type*} (S : Finset β) (v : β → 𝔽) (c : β → ℝ)
    (h : ∀ b ∈ S, Bq a u (v b) = 0) : Bq a u (∑ b ∈ S, c b • v b) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Bq_zero ha u
  | insert b S hb ih =>
    rw [sum_insert hb, Bq_add ha, ih fun b' hb' => h b' (mem_insert_of_mem hb')]
    have := Bq_smul ha u (v b) 1 (c b)
    rw [one_smul, h b (mem_insert_self _ _), mul_zero] at this
    rw [this, add_zero]

/-- 极化的界。 -/
lemma Bq_le (ha : F.Nice X a) {B : ℝ}
    (hB : ∀ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ => ((a (s • f) : ℝ) : ℂ)) 0 ≤ B)
    {u v : 𝔽} (hu : ∀ x ∈ X, F.p x u ≤ 1) {ν : ℝ} (hν : 0 < ν) (hv : ∀ x ∈ X, F.p x v ≤ ν) :
    ‖Bq a u v‖ ≤ 12 * ν * B := by
  have h1 : v = ν • (ν⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
  have hv' : ∀ x ∈ X, F.p x (ν⁻¹ • v) ≤ 1 := fun x hx => by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hν), inv_mul_le_one₀ hν]
    exact hv x hx
  have h2 := Bq_smul ha u (ν⁻¹ • v) 1 ν
  rw [one_smul, ← h1] at h2
  rw [h2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_one, abs_of_pos hν, one_mul]
  have a1 := Dj_le ha hB (j := 2) (by norm_num [nj]) two_pos (v := u + ν⁻¹ • v) fun x hx =>
    (map_add_le_add _ _ _).trans (by linarith [hu x hx, hv' x hx])
  have a2 := Dj_le ha hB (j := 2) (by norm_num [nj]) one_pos hu
  have a3 := Dj_le ha hB (j := 2) (by norm_num [nj]) one_pos hv'
  have a4 : ‖Bq a u (ν⁻¹ • v)‖ ≤ 12 * B := by
    rw [Bq]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    norm_num [Nat.factorial] at a1 a2 a3 ⊢
    linarith
  calc _ ≤ ν * (12 * B) := mul_le_mul_of_nonneg_left a4 hν.le
    _ = _ := by ring

/-- 偶函数的奇数阶导数为零。 -/
lemma Dj_odd (hev : ∀ φ, a (-φ) = a φ) {j : ℕ} (hj : Odd j) (v : 𝔽) : Dj j a v = 0 := by
  have h1 := iteratedDeriv_comp_neg j (fun s : ℝ => ((a (s • v) : ℝ) : ℂ)) 0
  have h2 : (fun s : ℝ => ((a (-s • v) : ℝ) : ℂ)) = fun s : ℝ => ((a (s • v) : ℝ) : ℂ) := by
    funext s; rw [neg_smul, hev]
  rw [h2, neg_zero, hj.neg_one_pow, neg_one_smul] at h1
  rw [Dj]
  have h3 : (2 : ℂ) * iteratedDeriv j (fun s : ℝ => ((a (s • v) : ℝ) : ℂ)) 0 = 0 := by
    linear_combination h1
  simpa using h3

/-! ### 由零点处的导数与六阶导数控制射流 -/

/-- **核心估计**：平面 `span(φ, f)` 上零点处不超过五阶的导数 `≤ ε₀`，六阶导数由射流控制。 -/
theorem taylor_core (ha : F.Nice X a) {A : ℝ} {g : 𝔽 → ℝ} (hA : 0 ≤ A) (hg0 : ∀ φ, 0 ≤ g φ)
    (hg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ φ, g (t • φ) ≤ g φ)
    (hJ : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤ A * g φ)
    {φ f : 𝔽} {μ ε₀ : ℝ} (hμ : 0 < μ) (hφ : ∀ x ∈ X, F.p x φ ≤ μ) (hf : ∀ x ∈ X, F.p x f ≤ μ)
    (hε : 0 ≤ ε₀) (hT : ∀ j ≤ 5, ∀ q : ℝ × ℝ, ‖q‖ ≤ 1 → ‖Dj j a (pl φ f q)‖ ≤ ε₀) :
    J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤ 49 * 6 ^ 6 * (ε₀ + (2 * μ) ^ 6 * (A * g φ)) := by
  set H := Pf a φ f with hH
  have hHs : ContDiff ℝ nj H := ha.pf φ f
  have hG : 0 ≤ A * g φ := mul_nonneg hA (hg0 φ)
  set M : ℝ := 6 ^ 6 * (ε₀ + (2 * μ) ^ 6 * (A * g φ)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hpw : ∀ q : ℝ × ℝ, ‖q‖ ≤ 1 → ∀ x ∈ X, F.p x (pl φ f q) ≤ 2 * μ := fun q hq x hx => by
    rw [pl_apply]
    refine (map_add_le_add _ _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul]
    have h1 := (norm_fst_le q).trans hq
    have h2 := (norm_snd_le q).trans hq
    have h3 := mul_le_mul h1 (hφ x hx) (apply_nonneg _ _) zero_le_one
    have h4 := mul_le_mul h2 (hf x hx) (apply_nonneg _ _) zero_le_one
    linarith
  -- 零点
  have b0 : ∀ j ≤ 5, ‖iteratedFDeriv ℝ j H 0‖ ≤ M := fun j hj => by
    have hj6 : j ≤ nj := hj.trans (by norm_num [nj])
    refine (Polar.norm_le_of_diag _ (fun σ v => Polar.symm_iter j (hHs.of_le (by exact_mod_cast hj6)) 0 σ v)
      hε fun v hv => ?_).trans ?_
    · rw [← Dj_pl ha φ f hj6]
      refine (hT j hj v hv).trans (le_mul_of_one_le_left hε ?_)
      exact_mod_cast j.factorial_pos
    · have h1 : (j : ℝ) ^ j ≤ 6 ^ 6 := by interval_cases j <;> norm_num
      rw [hM]
      refine mul_le_mul h1 (le_add_of_nonneg_right (by positivity)) hε (by norm_num)
  -- 六阶
  have b6 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖iteratedFDeriv ℝ 6 H (t, 0)‖ ≤ M := fun t h0 h1 => by
    refine (Polar.norm_le_of_diag _ (fun σ v => Polar.symm_iter 6 hHs (t, 0) σ v)
      (B := (2 * μ) ^ 6 * (A * g φ)) (by positivity) fun v hv => ?_).trans ?_
    · have h2μ : 0 < 2 * μ := by linarith
      rw [← Polar.line_iter (n := nj) (by norm_num [nj]) hHs]
      set w := pl φ f v with hw
      set w' := (2 * μ)⁻¹ • w with hw'
      have e1 : (fun s : ℝ => H ((t, 0) + s • v)) = fun s : ℝ =>
          (fun r : ℝ => ((a (t • φ + r • w') : ℝ) : ℂ)) ((2 * μ) * s) := by
        funext s
        have h2 : pl φ f ((t, 0) + s • v) = t • φ + ((2 * μ) * s) • w' := by
          rw [map_add, map_smul, pl_apply φ f (t, 0), hw', smul_smul]
          have : 2 * μ * s * (2 * μ)⁻¹ = s := by field_simp
          rw [this]; simp [hw]
        simp only [hH, Pf, h2]
      have hd : ∀ r, D2at (fun r : ℝ => ((a (t • φ + r • w') : ℝ) : ℂ)) r := ha.d2 (t • φ) w'
      rw [e1, JetK.iter_scale hd (by norm_num [nj])]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2μ]
      have h3 := (norm_iter_le (n := nj) (m := 6) (by norm_num [nj])
        (fun r : ℝ => ((a (t • φ + r • w') : ℝ) : ℂ)) 0)
      have h4 := hJ (t • φ) w' fun x hx => by
        rw [hw', map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h2μ), inv_mul_le_one₀ h2μ]
        exact hpw v hv x hx
      have h5 : A * g (t • φ) ≤ A * g φ := mul_le_mul_of_nonneg_left (hg t h0 h1 φ) hA
      calc _ ≤ (2 * μ) ^ 6 * ((Nat.factorial 6 : ℝ) * (A * g φ)) := by
            refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
        _ = _ := by ring
    · rw [hM]
      refine mul_le_mul (by norm_num) (le_add_of_nonneg_left hε) (by positivity) (by norm_num)
  -- 沿线段逐阶降
  have key : ∀ k ≤ 6, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖iteratedFDeriv ℝ (6 - k) H (t, 0)‖ ≤ (k + 1) * M := by
    intro k
    induction k with
    | zero => intro _ t h0 h1; simpa using b6 t h0 h1
    | succ k ih =>
      intro hk t h0 h1
      set m := 6 - (k + 1) with hm
      have hm1 : 6 - k = m + 1 := by omega
      have hm5 : m ≤ 5 := by omega
      set S : Set (ℝ × ℝ) := segment ℝ (0, 0) (1, 0) with hS
      have hSm : ∀ p ∈ S, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ p = (r, 0) := fun p hp => by
        obtain ⟨α, β, h2, h3, h4, rfl⟩ := hp
        exact ⟨β, h3, by linarith, by simp⟩
      have hdiff : ∀ p ∈ S, DifferentiableAt ℝ (iteratedFDeriv ℝ m H) p := fun p _ =>
        (hHs.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast (show m < nj by unfold nj; omega))) p
      have hbd : ∀ p ∈ S, ‖fderiv ℝ (iteratedFDeriv ℝ m H) p‖ ≤ (k + 1) * M := fun p hp => by
        obtain ⟨r, h2, h3, rfl⟩ := hSm p hp
        rw [norm_fderiv_iteratedFDeriv, ← hm1]
        exact ih (by omega) r h2 h3
      have h2 := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (convex_segment _ _)
        (left_mem_segment ℝ _ _) (show ((t, 0) : ℝ × ℝ) ∈ S from ⟨1 - t, t, by linarith, h0, by ring, by simp⟩)
      have h3 : ‖((t, 0) : ℝ × ℝ) - (0, 0)‖ ≤ 1 := by
        rw [Prod.norm_def]; simp [abs_of_nonneg h0, h1]
      have h4 := norm_le_norm_add_norm_sub (iteratedFDeriv ℝ m H (0, 0)) (iteratedFDeriv ℝ m H (t, 0))
      have h5 := b0 m hm5
      have h6 : ((0, 0) : ℝ × ℝ) = 0 := rfl
      rw [h6] at h2 h4 h3
      have h7 : ((k : ℝ) + 1) * M * ‖((t, 0) : ℝ × ℝ) - 0‖ ≤ (k + 1) * M :=
        mul_le_of_le_one_right (by positivity) h3
      rw [norm_sub_rev] at h4
      push_cast
      linarith
  -- 结论
  have e : (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) = fun s : ℝ => H ((1, 0) + s • (0, 1)) := by
    funext s
    simp only [hH, Pf, pl_apply]; simp
  have fin : ∀ m ∈ range (nj + 1), ‖iteratedDeriv m (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0‖ /
      (m.factorial : ℝ) ≤ 7 * M := by
    intro m hm
    have hm6 : m ≤ 6 := by have := mem_range.1 hm; unfold nj at this; omega
    have h1 := key (6 - m) (by omega) 1 zero_le_one le_rfl
    rw [show 6 - (6 - m) = m by omega] at h1
    have h2 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
    refine (div_le_self (norm_nonneg _) h2).trans ?_
    rw [e, Polar.line_iter (n := nj) hm6 hHs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have h3 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    rw [prod_const, h3, one_pow, mul_one]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hM0)
    have : ((6 - m : ℕ) : ℝ) ≤ 6 := by exact_mod_cast Nat.sub_le _ _
    linarith
  calc _ ≤ ∑ _m ∈ range (nj + 1), 7 * M := sum_le_sum fin
    _ = 49 * M := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num [nj]; ring
    _ = _ := by rw [hM]; ring

/-! ### 提取 `1`、`φ²`、`φ∂φ`、`φ⁴` 之后的收缩 -/

/-- 标度变换后的场的分解：常数部分 `≤ λN`，线性部分 `≤ λδN`，余项 `≤ λδ²N`。 -/
def Dec (F : Fld 𝔽 L) (X : Finset Blk) (one : 𝔽) (ξ : Fin 3 → 𝔽) (lam δ N : ℝ) (w : 𝔽) : Prop :=
  ∃ (α : ℝ) (β : Fin 3 → ℝ) (r : 𝔽), w = α • one + (∑ ν, β ν • ξ ν + r) ∧ |α| ≤ lam * N ∧
    (∀ x ∈ X, F.p x (∑ ν, β ν • ξ ν) ≤ lam * δ * N) ∧ ∀ x ∈ X, F.p x r ≤ lam * δ ^ 2 * N

variable {one : 𝔽} {ξ : Fin 3 → 𝔽} {lam δ N P : ℝ}

lemma Dec.comb {φ f : 𝔽} (hφ : Dec F X one ξ lam δ P φ) (hf : Dec F X one ξ lam δ 1 f)
    {q : ℝ × ℝ} (hq : ‖q‖ ≤ 1) : Dec F X one ξ lam δ (P + 1) (pl φ f q) := by
  obtain ⟨α, β, r, e, h1, h2, h3⟩ := hφ
  obtain ⟨α', β', r', e', h1', h2', h3'⟩ := hf
  have q1 : |q.1| ≤ 1 := (norm_fst_le q).trans hq
  have q2 : |q.2| ≤ 1 := (norm_snd_le q).trans hq
  have es : ∑ ν, (q.1 * β ν + q.2 * β' ν) • ξ ν = q.1 • ∑ ν, β ν • ξ ν + q.2 • ∑ ν, β' ν • ξ ν := by
    rw [smul_sum, smul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun ν _ => by rw [add_smul, mul_smul, mul_smul]
  refine ⟨q.1 * α + q.2 * α', fun ν => q.1 * β ν + q.2 * β' ν, q.1 • r + q.2 • r', ?_, ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [pl_apply, es, e, e']; module
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul q1 h1 (abs_nonneg _) zero_le_one
    have := mul_le_mul q2 h1' (abs_nonneg _) zero_le_one
    linarith
  · rw [es]
    refine (map_add_le_add _ _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul]
    have := mul_le_mul q1 (h2 x hx) (apply_nonneg _ _) zero_le_one
    have := mul_le_mul q2 (h2' x hx) (apply_nonneg _ _) zero_le_one
    simp only [Real.norm_eq_abs]; linarith
  · refine (map_add_le_add _ _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul]
    have := mul_le_mul q1 (h3 x hx) (apply_nonneg _ _) zero_le_one
    have := mul_le_mul q2 (h3' x hx) (apply_nonneg _ _) zero_le_one
    simp only [Real.norm_eq_abs]; linarith

/-- 收缩估计中的常数。 -/
def C6 : ℝ := 49 * 6 ^ 6 * (2 ^ 18 + 6 ^ 6)

/-- 零点处的条件：对 `1`、`(1,1)`、`(1,x_μ)`、`(1,1,1,1)` 的导数为零。 -/
structure Nrm0 (a : 𝔽 → ℝ) (one : 𝔽) (ξ : Fin 3 → 𝔽) : Prop where
  d0 : a 0 = 0
  d2 : Dj 2 a one = 0
  d2x : ∀ ν, Bq a one (ξ ν) = 0
  d4 : Dj 4 a one = 0

/-- **六阶 Taylor 收缩**，因子 `λ²δ²`。 -/
theorem taylor6 (ha : F.Nice X a) (hev : ∀ φ, a (-φ) = a φ) {A : ℝ} {g : 𝔽 → ℝ} (hA : 0 ≤ A)
    (hg0 : ∀ φ, 0 ≤ g φ) (hg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ φ, g (t • φ) ≤ g φ)
    (hJ : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤ A * g φ)
    (h1 : ∀ x ∈ X, F.p x one ≤ 1) (h0 : Nrm0 a one ξ) (hl : 0 < lam) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlδ : lam ^ 2 ≤ δ) (hP : 0 ≤ P) {φ f : 𝔽} (hφ : Dec F X one ξ lam δ P φ)
    (hf : Dec F X one ξ lam δ 1 f) :
    J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤
      C6 * (lam ^ 2 * δ ^ 2) * (1 + P) ^ 6 * (A * g φ) := by
  set N := P + 1 with hN
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  set G := A * g φ with hG
  have hG0 : 0 ≤ G := mul_nonneg hA (hg0 φ)
  have hB : ∀ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ => ((a (s • f) : ℝ) : ℂ)) 0 ≤ G := fun f hf => by
    have h2 := hJ 0 f hf
    simp only [zero_add] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hA)
    simpa using hg 0 le_rfl zero_le_one φ
  -- 单个方向的估计
  have hT : ∀ w, Dec F X one ξ lam δ N w → ∀ j ≤ 5, ‖Dj j a w‖ ≤ 2 ^ 18 * (lam ^ 2 * δ ^ 2 * N ^ 4 * G) := by
    rintro w ⟨α, β, r, e, h2, h3, h4⟩ j hj
    set v := ∑ ν, β ν • ξ ν + r with hv
    set ν := 2 * (lam * δ * N) with hνdef
    have hν0 : 0 < ν := by positivity
    have hr0 : 0 < lam * δ ^ 2 * N := by positivity
    have hvν : ∀ x ∈ X, F.p x v ≤ ν := fun x hx => by
      have h5 : lam * δ ^ 2 * N ≤ lam * δ * N := by
        have : δ ^ 2 ≤ δ := by nlinarith
        gcongr
      refine (map_add_le_add _ _ _).trans ((add_le_add (h3 x hx) (h4 x hx)).trans ?_)
      rw [hνdef]; linarith
    have hnn : 0 ≤ 2 ^ 18 * (lam ^ 2 * δ ^ 2 * N ^ 4 * G) := by positivity
    have hodd : Odd j → ‖Dj j a w‖ ≤ 2 ^ 18 * (lam ^ 2 * δ ^ 2 * N ^ 4 * G) := fun h5 => by
      rw [Dj_odd hev h5, norm_zero]; exact hnn
    interval_cases j
    · rw [Dj, iteratedDeriv_zero, zero_smul, h0.d0]; simpa using hnn
    · exact hodd (by decide)
    · -- 二阶
      have h5 : Bq a one v = Bq a one r := by
        rw [hv, Bq_add ha, Bq_sum ha one univ ξ β fun ν _ => h0.d2x ν, zero_add]
      rw [e, Dj2_add ha, h0.d2, mul_zero, zero_add, h5]
      have h6 := Bq_le ha hB h1 hr0 h4
      have h7 := Dj_le ha hB (j := 2) (by norm_num [nj]) hν0 hvν
      have h8 : (0 : ℝ) ≤ lam ^ 2 * δ ^ 2 * G := by positivity
      have h9 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
      calc _ ≤ ‖(α : ℂ) * Bq a one r‖ + ‖Dj 2 a v‖ := norm_add_le _ _
        _ ≤ lam * N * (12 * (lam * δ ^ 2 * N) * G) + ν ^ 2 * ((Nat.factorial 2 : ℝ) * G) := by
            refine add_le_add ?_ h7
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul h2 h6 (norm_nonneg _) (by positivity)
        _ = 20 * (lam ^ 2 * δ ^ 2 * G * N ^ 2) := by rw [hνdef]; norm_num [Nat.factorial]; ring
        _ ≤ 20 * (lam ^ 2 * δ ^ 2 * G * N ^ 4) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg h8 (pow_nonneg hN0.le 4)]
    · exact hodd (by decide)
    · -- 四阶
      set u' := (1 / 2 : ℝ) • one with hu'
      set v' := (1 / 2 * ν⁻¹ : ℝ) • v with hv'
      set D := iteratedFDeriv ℝ 4 (Pf a u' v') 0 with hD
      have h4n : 4 ≤ nj := by norm_num [nj]
      have pu : ∀ x ∈ X, F.p x u' ≤ 1 / 2 := fun x hx => by
        rw [hu', map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith [h1 x hx]
      have pv : ∀ x ∈ X, F.p x v' ≤ 1 / 2 := fun x hx => by
        rw [hv', map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc]
        have : ν⁻¹ * F.p x v ≤ 1 := by rw [inv_mul_le_one₀ hν0]; exact hvν x hx
        linarith
      have hDn : ‖D‖ ≤ (4 : ℕ) ^ 4 * G := by
        refine Polar.iter_le h4n (ha.pf u' v') fun q hq => ?_
        have h5 := hB (pl u' v' q) fun x hx => by
          rw [pl_apply]
          refine (map_add_le_add _ _ _).trans ?_
          rw [map_smul_eq_mul (F.p x) q.1, map_smul_eq_mul (F.p x) q.2]
          have k1 : ‖q.1‖ ≤ 1 := (norm_fst_le q).trans hq
          have k2 : ‖q.2‖ ≤ 1 := (norm_snd_le q).trans hq
          have k3 := mul_le_mul k1 (pu x hx) (apply_nonneg _ _) zero_le_one
          have k4 := mul_le_mul k2 (pv x hx) (apply_nonneg _ _) zero_le_one
          exact (add_le_add k3 k4).trans (by norm_num)
        refine le_trans (le_of_eq ?_) h5
        congr 1; funext s
        rw [Pf, zero_add, map_smul]
      have e1 : w = pl u' v' (2 * α, 2 * ν) := by
        rw [pl_apply, hu', hv', smul_smul, smul_smul, e]
        have : 2 * ν * (1 / 2 * ν⁻¹) = 1 := by field_simp
        simp only [this, one_smul]
        congr 2; ring
      have e2 : α • one = pl u' v' (2 * α, 0) := by
        rw [pl_apply, hu', smul_smul]; simp only [zero_smul, add_zero]; congr 1; ring
      have z : D (fun _ => (2 * α, 0)) = 0 := by
        rw [hD, ← Dj_pl ha u' v' h4n, ← e2, Dj_smul ha h4n, h0.d4, mul_zero]
      have e3 : Dj 4 a w = D (fun _ => (2 * α, 2 * ν)) - D (fun _ => (2 * α, 0)) := by
        rw [z, sub_zero, e1, Dj_pl ha u' v' h4n]
      have n1 : ‖((2 * α, 2 * ν) : ℝ × ℝ)‖ ≤ 4 * (lam * N) := by
        rw [Prod.norm_def, max_le_iff]
        constructor
        · simp only [Real.norm_eq_abs, abs_mul, abs_two]
          have : 0 ≤ lam * N := by positivity
          linarith
        · simp only [Real.norm_eq_abs]
          rw [abs_of_pos (by positivity), hνdef]
          have : lam * δ * N ≤ lam * N := by
            have := mul_le_mul_of_nonneg_left hδ1 (by positivity : 0 ≤ lam * N)
            linarith
          linarith
      have n2 : ‖((2 * α, 0) : ℝ × ℝ)‖ ≤ 4 * (lam * N) := by
        refine le_trans ?_ n1
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le_max le_rfl (by simp)
      have n3 : ‖((2 * α, 2 * ν) : ℝ × ℝ) - (2 * α, 0)‖ ≤ 4 * (lam * δ * N) := by
        rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def]
        simp only [norm_zero, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity), max_eq_right (by positivity), hνdef]
        linarith
      have h5 := D.norm_image_sub_le (fun _ => (2 * α, 2 * ν)) (fun _ => (2 * α, 0))
      rw [e3]
      refine h5.trans ?_
      have h6 : ‖(fun _ : Fin 4 => ((2 * α, 2 * ν) : ℝ × ℝ))‖ ≤ 4 * (lam * N) :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => n1
      have h7 : ‖(fun _ : Fin 4 => ((2 * α, 0) : ℝ × ℝ))‖ ≤ 4 * (lam * N) :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => n2
      have h8 : ‖(fun _ : Fin 4 => ((2 * α, 2 * ν) : ℝ × ℝ)) - fun _ => (2 * α, 0)‖ ≤ 4 * (lam * δ * N) :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => n3
      have h9 : max ‖(fun _ : Fin 4 => ((2 * α, 2 * ν) : ℝ × ℝ))‖ ‖(fun _ : Fin 4 => ((2 * α, 0) : ℝ × ℝ))‖ ≤
          4 * (lam * N) := max_le h6 h7
      have h10 : (0 : ℝ) ≤ max ‖(fun _ : Fin 4 => ((2 * α, 2 * ν) : ℝ × ℝ))‖
          ‖(fun _ : Fin 4 => ((2 * α, 0) : ℝ × ℝ))‖ := le_max_of_le_left (norm_nonneg _)
      rw [Fintype.card_fin]
      calc _ ≤ ((4 : ℕ) ^ 4 * G) * (4 : ℕ) * (4 * (lam * N)) ^ (4 - 1) * (4 * (lam * δ * N)) := by
            gcongr
        _ = 2 ^ 18 * ((lam ^ 2 * lam ^ 2 * δ) * N ^ 4 * G) := by norm_num; ring
        _ ≤ 2 ^ 18 * ((lam ^ 2 * δ * δ) * N ^ 4 * G) := by gcongr
        _ = _ := by ring
    · exact hodd (by decide)
  -- 用核心估计
  have hl3 : ∀ {w : 𝔽} {M : ℝ}, 0 ≤ M → M ≤ N → Dec F X one ξ lam δ M w → ∀ x ∈ X, F.p x w ≤ 3 * (lam * N) := by
    rintro w M hM0 hM ⟨α, β, r, e, h2, h3, h4⟩ x hx
    rw [e]
    have a1 : F.p x (α • one) ≤ lam * N := by
      rw [map_smul_eq_mul, Real.norm_eq_abs]
      calc _ ≤ lam * M * 1 := mul_le_mul h2 (h1 x hx) (apply_nonneg _ _) (by positivity)
        _ ≤ _ := by rw [mul_one]; gcongr
    have a2 : lam * δ * M ≤ lam * N := by
      calc _ ≤ lam * 1 * N := by gcongr
        _ = _ := by ring
    have a3 : lam * δ ^ 2 * M ≤ lam * N := by
      calc _ ≤ lam * 1 * N := by
            have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
            gcongr
        _ = _ := by ring
    refine (map_add_le_add _ _ _).trans ?_
    have := (map_add_le_add (F.p x) (∑ ν, β ν • ξ ν) r)
    linarith [h3 x hx, h4 x hx]
  have h2 := taylor_core ha hA hg0 hg hJ (μ := 3 * (lam * N)) (ε₀ := 2 ^ 18 * (lam ^ 2 * δ ^ 2 * N ^ 4 * G))
    (by positivity) (hl3 hP (by linarith) hφ) (hl3 zero_le_one hN1 hf) (by positivity)
    fun j hj q hq => hT _ (hφ.comb hf hq) j hj
  refine h2.trans ?_
  rw [← hG, show 1 + P = N by ring, C6]
  have h3 : lam ^ 4 ≤ δ ^ 2 := by
    calc lam ^ 4 = (lam ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlδ 2
  have h4 : N ^ 4 ≤ N ^ 6 := pow_le_pow_right₀ hN1 (by norm_num)
  calc _ = 49 * 6 ^ 6 * (2 ^ 18 * (lam ^ 2 * δ ^ 2 * N ^ 4 * G) + 6 ^ 6 * (lam ^ 2 * lam ^ 4 * N ^ 6 * G)) := by ring
    _ ≤ 49 * 6 ^ 6 * (2 ^ 18 * (lam ^ 2 * δ ^ 2 * N ^ 6 * G) + 6 ^ 6 * (lam ^ 2 * δ ^ 2 * N ^ 6 * G)) := by gcongr
    _ = _ := by ring

end Fld

end Flow

end ConformalPhi4
