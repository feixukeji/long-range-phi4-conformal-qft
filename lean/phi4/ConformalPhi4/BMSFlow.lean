/-
引理 8.1，以 [2] 的一步映射的估计为前提。

前提采用《核实报告》附录 B 的 B13、B14（[2] 的 (6.4)–(6.7)、(6.15)、(6.16)、Lemma 5.9、6.1 的改正形式），
写成结构 `Flow`。`R` 与 `𝐰` 所在的空间是任意实赋范空间，不要求完备。B15（双曲性）在这里推出，不作假设。
-/
import ConformalPhi4.CriticalOrbit
import Mathlib.Analysis.Normed.Module.Basic

open Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace BMS

variable {𝓡 𝓦 : Type*} [NormedAddCommGroup 𝓡] [NormedSpace ℝ 𝓡] [NormedAddCommGroup 𝓦]
  [NormedSpace ℝ 𝓦]

/-- 状态 `u = (g̃, μ, R, 𝐰)`。 -/
abbrev State (𝓡 𝓦 : Type*) := ℝ × ℝ × 𝓡 × 𝓦

/-- 盒范数，权为 `a = ε^{3/2}`、`b = ε^{2-δ}`、`d = ε^{11/4-η}`、`c = c_w`。 -/
noncomputable def nrm (a b d c : ℝ) (u : State 𝓡 𝓦) : ℝ :=
  max |u.2.1 / b| (max |u.1 / a| (max (‖u.2.2.1‖ / d) (‖u.2.2.2‖ / c)))

/-- 一步映射的数据。 -/
structure FlowMap (𝓡 𝓦 : Type*) [NormedAddCommGroup 𝓡] [NormedSpace ℝ 𝓡] [NormedAddCommGroup 𝓦]
    [NormedSpace ℝ 𝓦] where
  /-- `2 - L^ε` -/
  θ : ℝ
  /-- `L^{(3+ε)/2}` -/
  lam : ℝ
  xi : State 𝓡 𝓦 → ℝ
  rho : State 𝓡 𝓦 → ℝ
  U : State 𝓡 𝓦 → 𝓡
  /-- `𝐯` -/
  v0 : 𝓦
  /-- `𝐰 ↦ 𝐰_L` -/
  lin : 𝓦 →ₗ[ℝ] 𝓦

/-- `f(u)`。 -/
def FlowMap.f (F : FlowMap 𝓡 𝓦) (u : State 𝓡 𝓦) : State 𝓡 𝓦 :=
  (F.θ * u.1 + F.xi u, F.lam * u.2.1 + F.rho u, F.U u, F.v0 + F.lin u.2.2.2)

/-- 一步映射的界与 Lipschitz 界，数值常数留作参数。 -/
structure Bounds (F : FlowMap 𝓡 𝓦) (a b d c x y x' y' κ ρ : ℝ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  d_pos : 0 < d
  c_pos : 0 < c
  θ_nonneg : 0 ≤ F.θ
  lam_pos : 0 < F.lam
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ 1
  ρ_gt : 1 < ρ
  xi_bd : ∀ u, nrm a b d c u ≤ 1 / 4 → |F.xi u| ≤ a * x
  rho_bd : ∀ u, nrm a b d c u ≤ 1 / 4 → |F.rho u| ≤ b * y
  U_bd : ∀ u, nrm a b d c u ≤ 1 / 4 → ‖F.U u‖ ≤ d * (1 / 4)
  w_bd : ∀ w, ‖w‖ ≤ c → ‖F.v0 + F.lin w‖ ≤ c * (1 / 4)
  xi_lip : ∀ u u', nrm a b d c u ≤ 1 / 4 → nrm a b d c u' ≤ 1 / 4 →
    |F.xi u - F.xi u'| ≤ a * x' * nrm a b d c (u - u')
  rho_lip : ∀ u u', nrm a b d c u ≤ 1 / 4 → nrm a b d c u' ≤ 1 / 4 →
    |F.rho u - F.rho u'| ≤ b * y' * nrm a b d c (u - u')
  U_lip : ∀ u u', nrm a b d c u ≤ 1 / 4 → nrm a b d c u' ≤ 1 / 4 →
    ‖F.U u - F.U u'‖ ≤ d * κ * nrm a b d c (u - u')
  lin_bd : ∀ w, ‖F.lin w‖ ≤ κ * ‖w‖
  num1 : F.θ * (1 / 4) + x ≤ 1 / 4
  num2 : F.θ + x' ≤ κ
  num3 : 1 / 4 + y < F.lam * (1 / 4)
  num4 : ρ + y' ≤ F.lam

variable {F : FlowMap 𝓡 𝓦} {a b d c x y x' y' κ ρ : ℝ}

/-- 归一化坐标 `(μ/b, (g̃/a, R/d, 𝐰/c))`，在其中盒范数就是乘积空间的范数。 -/
noncomputable def toState (a b d c : ℝ) (z : ℝ × (ℝ × 𝓡 × 𝓦)) : State 𝓡 𝓦 :=
  (a * z.2.1, b * z.1, d • z.2.2.1, c • z.2.2.2)

noncomputable def ofState (a b d c : ℝ) (u : State 𝓡 𝓦) : ℝ × (ℝ × 𝓡 × 𝓦) :=
  (u.2.1 / b, (u.1 / a, d⁻¹ • u.2.2.1, c⁻¹ • u.2.2.2))

lemma toState_ofState (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hc : c ≠ 0) (u : State 𝓡 𝓦) :
    toState a b d c (ofState a b d c u) = u := by
  obtain ⟨g, μ, R, w⟩ := u
  simp only [toState, ofState, smul_smul, mul_inv_cancel₀ hd, mul_inv_cancel₀ hc, one_smul,
    mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb]

lemma ofState_toState (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hc : c ≠ 0)
    (z : ℝ × (ℝ × 𝓡 × 𝓦)) : ofState a b d c (toState a b d c z) = z := by
  obtain ⟨m, g, R, w⟩ := z
  simp only [toState, ofState, smul_smul, inv_mul_cancel₀ hd, inv_mul_cancel₀ hc, one_smul]
  rw [mul_div_cancel_left₀ _ ha, mul_div_cancel_left₀ _ hb]

lemma norm_ofState (hd : 0 < d) (hc : 0 < c) (u : State 𝓡 𝓦) :
    ‖ofState a b d c u‖ = nrm a b d c u := by
  simp only [ofState, nrm, Prod.norm_def, Real.norm_eq_abs, norm_smul, norm_inv,
    abs_of_pos hd, abs_of_pos hc, div_eq_inv_mul]

lemma nrm_toState (h : Bounds F a b d c x y x' y' κ ρ) (z : ℝ × (ℝ × 𝓡 × 𝓦)) :
    nrm a b d c (toState a b d c z) = ‖z‖ := by
  rw [← norm_ofState h.d_pos h.c_pos,
    ofState_toState h.a_pos.ne' h.b_pos.ne' h.d_pos.ne' h.c_pos.ne']

lemma toState_sub (z z' : ℝ × (ℝ × 𝓡 × 𝓦)) :
    toState a b d c (z - z') = toState a b d c z - toState a b d c z' := by
  simp only [toState, Prod.fst_sub, Prod.snd_sub, mul_sub, smul_sub, Prod.mk_sub_mk]

/-- 归一化坐标中的 `ρ̃` 与其余分量。 -/
noncomputable def rho' (F : FlowMap 𝓡 𝓦) (a b d c : ℝ) (z : ℝ × (ℝ × 𝓡 × 𝓦)) : ℝ :=
  F.rho (toState a b d c z) / b

noncomputable def U' (F : FlowMap 𝓡 𝓦) (a b d c : ℝ) (z : ℝ × (ℝ × 𝓡 × 𝓦)) : ℝ × 𝓡 × 𝓦 :=
  (F.θ * z.2.1 + F.xi (toState a b d c z) / a, d⁻¹ • F.U (toState a b d c z),
    c⁻¹ • (F.v0 + F.lin (c • z.2.2.2)))

lemma toState_step (h : Bounds F a b d c x y x' y' κ ρ) (z : ℝ × (ℝ × 𝓡 × 𝓦)) :
    toState a b d c (CriticalOrbit.step F.lam (rho' F a b d c) (U' F a b d c) z) =
      F.f (toState a b d c z) := by
  have ha := h.a_pos.ne'
  have hb := h.b_pos.ne'
  have hd := h.d_pos.ne'
  have hc := h.c_pos.ne'
  simp only [toState, CriticalOrbit.step, FlowMap.f, rho', U', smul_smul, mul_inv_cancel₀ hd,
    mul_inv_cancel₀ hc, one_smul]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show a * (F.θ * z.2.1 + _ / a) = F.θ * (a * z.2.1) + _
    field_simp
  · show b * (F.lam * z.1 + _ / b) = F.lam * (b * z.1) + _
    field_simp

lemma mem_box_iff (h : Bounds F a b d c x y x' y' κ ρ) (z : ℝ × (ℝ × 𝓡 × 𝓦)) :
    z ∈ CriticalOrbit.box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4) ↔ nrm a b d c (toState a b d c z) ≤ 1 / 4 := by
  rw [nrm_toState h, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  rfl

lemma U'_lip (h : Bounds F a b d c x y x' y' κ ρ) {z z' : ℝ × (ℝ × 𝓡 × 𝓦)}
    (hz : z ∈ CriticalOrbit.box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4))
    (hz' : z' ∈ CriticalOrbit.box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4)) :
    ‖U' F a b d c z - U' F a b d c z'‖ ≤ κ * ‖z - z'‖ := by
  have h1 := (mem_box_iff h z).1 hz
  have h2 := (mem_box_iff h z').1 hz'
  have hN : nrm a b d c (toState a b d c z - toState a b d c z') = ‖z - z'‖ := by
    rw [← toState_sub, nrm_toState h]
  have hz1 : |z.2.1 - z'.2.1| ≤ ‖z - z'‖ :=
    (norm_fst_le (z.2 - z'.2)).trans (norm_snd_le (z - z'))
  have hz2 : ‖z.2.2.2 - z'.2.2.2‖ ≤ ‖z - z'‖ :=
    (norm_snd_le (z.2.2 - z'.2.2)).trans
      ((norm_snd_le (z.2 - z'.2)).trans (norm_snd_le (z - z')))
  have hn : 0 ≤ ‖z - z'‖ := norm_nonneg _
  rw [U', U', Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_def, Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_)
  · have h3 := h.xi_lip _ _ h1 h2
    rw [hN] at h3
    have h4 : |F.xi (toState a b d c z) / a - F.xi (toState a b d c z') / a| ≤ x' * ‖z - z'‖ := by
      rw [← sub_div, abs_div, abs_of_pos h.a_pos, div_le_iff₀ h.a_pos]
      linarith
    have h5 : F.θ * z.2.1 + F.xi (toState a b d c z) / a -
        (F.θ * z'.2.1 + F.xi (toState a b d c z') / a) = F.θ * (z.2.1 - z'.2.1) +
          (F.xi (toState a b d c z) / a - F.xi (toState a b d c z') / a) := by ring
    simp only [Real.norm_eq_abs]
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h.θ_nonneg]
    have h6 := mul_le_mul_of_nonneg_left hz1 h.θ_nonneg
    have h7 := mul_le_mul_of_nonneg_right h.num2 hn
    linarith
  · have h3 := h.U_lip _ _ h1 h2
    rw [hN] at h3
    simp only
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h.d_pos,
      inv_mul_le_iff₀ h.d_pos]
    linarith
  · simp only
    rw [← smul_sub, add_sub_add_left_eq_sub, ← map_sub, ← smul_sub, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos h.c_pos, inv_mul_le_iff₀ h.c_pos]
    refine (h.lin_bd _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h.c_pos]
    have := mul_le_mul_of_nonneg_left hz2 (mul_nonneg h.κ_nonneg h.c_pos.le)
    linarith

lemma rho'_lip (h : Bounds F a b d c x y x' y' κ ρ) {z z' : ℝ × (ℝ × 𝓡 × 𝓦)}
    (hz : z ∈ CriticalOrbit.box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4))
    (hz' : z' ∈ CriticalOrbit.box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4)) :
    |rho' F a b d c z - rho' F a b d c z'| ≤ y' * ‖z - z'‖ := by
  have h3 := h.rho_lip _ _ ((mem_box_iff h z).1 hz) ((mem_box_iff h z').1 hz')
  rw [← toState_sub, nrm_toState h] at h3
  rw [rho', rho', ← sub_div, abs_div, abs_of_pos h.b_pos, div_le_iff₀ h.b_pos]
  linarith

theorem flowLip (h : Bounds F a b d c x y x' y' κ ρ) :
    CriticalOrbit.FlowLip F.lam (rho' F a b d c) (U' F a b d c) (1 / 4) (1 / 4) κ y' ρ where
  κ_nonneg := h.κ_nonneg
  κ_le := h.κ_le
  ρ_gt := h.ρ_gt
  gap := h.num4
  U_lip := fun _ hz _ hz' => U'_lip h hz hz'
  rho_lip := fun _ hz _ hz' => rho'_lip h hz hz'

lemma continuousOn_of_lip {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {g : X → Y} {s : Set X} {C : ℝ} (hg : ∀ z ∈ s, ∀ z' ∈ s, ‖g z - g z'‖ ≤ C * ‖z - z'‖) :
    ContinuousOn g s := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (max C 0).toNNReal) fun z hz z' hz' => ?_).continuousOn
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
  exact (hg z hz z' hz').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

theorem flowHyp (h : Bounds F a b d c x y x' y' κ ρ) :
    CriticalOrbit.FlowHyp F.lam (rho' F a b d c) (U' F a b d c) (1 / 4) (1 / 4) y where
  r_pos := by norm_num
  lam_pos := h.lam_pos
  gap := h.num3
  rho_bound := fun z hz => by
    have h1 := h.rho_bd _ ((mem_box_iff h z).1 hz)
    rw [rho', abs_div, abs_of_pos h.b_pos, div_le_iff₀ h.b_pos]; linarith
  U_maps := fun z hz => by
    have h1 := (mem_box_iff h z).1 hz
    have hz1 : |z.2.1| ≤ 1 / 4 := (norm_fst_le z.2).trans hz.2
    have hz2 : ‖z.2.2.2‖ ≤ 1 / 4 := (norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans hz.2)
    rw [U', Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · have h2 : |F.xi (toState a b d c z) / a| ≤ x := by
        rw [abs_div, abs_of_pos h.a_pos, div_le_iff₀ h.a_pos]; linarith [h.xi_bd _ h1]
      simp only [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h.θ_nonneg]
      linarith [mul_le_mul_of_nonneg_left hz1 h.θ_nonneg, h.num1]
    · simp only
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h.d_pos, inv_mul_le_iff₀ h.d_pos]
      exact h.U_bd _ h1
    · simp only
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h.c_pos, inv_mul_le_iff₀ h.c_pos]
      refine h.w_bd _ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h.c_pos]
      nlinarith [h.c_pos]
  rho_cont := continuousOn_of_lip (C := y') fun z hz z' hz' => by
    rw [Real.norm_eq_abs]; exact rho'_lip h hz hz'
  U_cont := continuousOn_of_lip (C := κ) fun z hz z' hz' => U'_lip h hz hz'

lemma toState_iterate (h : Bounds F a b d c x y x' y' κ ρ) (z : ℝ × (ℝ × 𝓡 × 𝓦)) (k : ℕ) :
    toState a b d c ((CriticalOrbit.step F.lam (rho' F a b d c) (U' F a b d c))^[k] z) =
      F.f^[k] (toState a b d c z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toState_step h, ih]

/-- **引理 8.1(b)**：两条留在 `B(1/4)` 中的轨道之差按 `κ^k` 衰减。 -/
theorem orbit_contraction (h : Bounds F a b d c x y x' y' κ ρ) {u u' : State 𝓡 𝓦}
    (hu : ∀ k, nrm a b d c (F.f^[k] u) ≤ 1 / 4) (hu' : ∀ k, nrm a b d c (F.f^[k] u') ≤ 1 / 4)
    (k : ℕ) : nrm a b d c (F.f^[k] u - F.f^[k] u') ≤ κ ^ k * nrm a b d c (u - u') := by
  have hto := toState_ofState (𝓡 := 𝓡) (𝓦 := 𝓦) h.a_pos.ne' h.b_pos.ne' h.d_pos.ne' h.c_pos.ne'
  have hb : ∀ v : State 𝓡 𝓦, (∀ k, nrm a b d c (F.f^[k] v) ≤ 1 / 4) → ∀ k,
      (CriticalOrbit.step F.lam (rho' F a b d c) (U' F a b d c))^[k] (ofState a b d c v) ∈
        CriticalOrbit.box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4) := fun v hv k => by
    rw [mem_box_iff h, toState_iterate h, hto]; exact hv k
  have key := (CriticalOrbit.contraction (flowLip h) (hb u hu) (hb u' hu')).2 k
  rw [← nrm_toState h, ← nrm_toState h, toState_sub, toState_sub, toState_iterate h,
    toState_iterate h, hto, hto] at key
  exact key

/-- **引理 8.1(a)**：给定 `(g̃₀, R₀, 𝐰₀)`，恰有一个 `μ₀`，`|μ₀| ≤ b/4`，使轨道永远留在 `B(1/4)` 中。 -/
theorem existsUnique_critical (h : Bounds F a b d c x y x' y' κ ρ) {g₀ : ℝ} {R₀ : 𝓡} {w₀ : 𝓦}
    (hg : |g₀| ≤ a / 4) (hR : ‖R₀‖ ≤ d / 4) (hw : ‖w₀‖ ≤ c / 4) :
    ∃! μ₀ : ℝ, |μ₀| ≤ b / 4 ∧ ∀ k, nrm a b d c (F.f^[k] (g₀, μ₀, R₀, w₀)) ≤ 1 / 4 := by
  have ha := h.a_pos
  have hb := h.b_pos
  have hd := h.d_pos
  have hc := h.c_pos
  set v₀ : ℝ × 𝓡 × 𝓦 := (g₀ / a, d⁻¹ • R₀, c⁻¹ • w₀) with hv₀
  have hv : ‖v₀‖ ≤ 1 / 4 := by
    rw [hv₀, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · simp only [Real.norm_eq_abs]
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; linarith
    · simp only
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd, inv_mul_le_iff₀ hd]; linarith
    · simp only
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc, inv_mul_le_iff₀ hc]; linarith
  have hto : ∀ m : ℝ, toState a b d c (m, v₀) = (g₀, b * m, R₀, w₀) := by
    intro m
    simp only [toState, hv₀, smul_smul, mul_inv_cancel₀ hd.ne', mul_inv_cancel₀ hc.ne', one_smul]
    rw [mul_div_cancel₀ _ ha.ne']
  obtain ⟨m, hm, horb⟩ := CriticalOrbit.exists_critical (flowHyp h) hv
  refine ⟨b * m, ⟨?_, fun k => ?_⟩, ?_⟩
  · rw [abs_mul, abs_of_pos hb]; nlinarith
  · rw [← hto, ← toState_iterate h]; exact (mem_box_iff h _).1 (horb k)
  · rintro μ' ⟨-, hμ'⟩
    have h1 : ∀ k, (CriticalOrbit.step F.lam (rho' F a b d c) (U' F a b d c))^[k] (μ' / b, v₀) ∈
        CriticalOrbit.box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4) := fun k => by
      rw [mem_box_iff h, toState_iterate h, hto, mul_div_cancel₀ _ hb.ne']; exact hμ' k
    have := CriticalOrbit.critical_unique (flowLip h) h1 horb
    rw [← this, mul_div_cancel₀ _ hb.ne']

end BMS

end ConformalPhi4
