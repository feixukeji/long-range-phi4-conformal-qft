/-
两组数据的 `Q e^{-V}` 之差，与 `R` 之差（多用一个方向导数）。
-/
import ConformalPhi4.QShape
import ConformalPhi4.PairPot

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace FSp

variable {E : FSp F} {g₀ A : ℝ}

open Classical in
/-- `Q(X; C, w, g) e^{-V(X; C, g, μ)}`，不是聚合物时为零。 -/
noncomputable def QV (E : FSp F) (j : ℕ) (X : Finset Blk) (c : CW) (g μ : ℝ) (φ : 𝔽) : ℝ :=
  if IsPoly L j X then E.Qf j X c g φ * Real.exp (-∑ x ∈ X, E.loc x (cV g μ (c.C 0)) φ) else 0

/-- 至少三个块时 `Q = 0`。 -/
lemma Qf_big {j : ℕ} {X : Finset Blk} (h : 3 ≤ X.card) (c : CW) (g : ℝ) (φ : 𝔽) : E.Qf j X c g φ = 0 := by
  rw [Qf, tX_empty h, setIntegral_empty, mul_zero]

/-- 形状的常数对一切 `X` 一致。 -/
lemma CB_SQ (hL : 0 < L) {j : ℕ} {X : Finset Blk} (hX : IsPoly L j X) (h2 : X.card ≤ 2) :
    (E.SQ hL j X hX).CB ≤ 2 * Nk * Shape.cPol ΦQ_pol * (1 + 60 * E.h) ^ Shape.dPol ΦQ_pol * (1 + 60 * E.h) := by
  have hh := E.h_pos
  have hc : (X.card : ℝ) ≤ 2 := by exact_mod_cast h2
  have hC : 0 ≤ Shape.cPol ΦQ_pol := (PI_bds.{0, 0} ΦQ_pol).choose_spec.choose_spec.1
  have h1 : (∫ r in tX X, nk (r.1 - r.2)) ≤ 2 * Nk :=
    (kern_bd X).trans (mul_le_mul_of_nonneg_right hc Nk_nonneg)
  have h3 : 1 + 12 * E.h + 2 * (12 * E.h) * X.card ≤ 1 + 60 * E.h := by nlinarith
  have h0 : 0 ≤ 1 + 12 * E.h + 2 * (12 * E.h) * X.card := by positivity
  have hN := Nk_nonneg
  show (∫ r in tX X, nk (r.1 - r.2)) * Shape.cPol ΦQ_pol *
    (1 + 12 * E.h + 2 * (12 * E.h) * X.card) ^ Shape.dPol ΦQ_pol * (1 + 12 * E.h + 2 * (12 * E.h) * X.card) ≤ _
  have h4 : 0 ≤ ∫ r in tX X, nk (r.1 - r.2) := integral_nonneg fun r => nk_nonneg _
  gcongr

section

variable [MeasurableAdd 𝔽]

set_option maxHeartbeats 1000000 in
/-- **`Q e^{-V}` 之差。** -/
theorem QV_diff (hL : 0 < L) (hB2 : E.B2) (hg₀ : 0 < g₀) (A : ℝ) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    ∃ C : ℝ, ∃ e : ℕ, 0 ≤ C ∧ ∀ (j : ℕ) (X : Finset Blk) (c c' : CW) (g μ g' μ' δ : ℝ), 0 ≤ δ →
      c.Ok B → c'.Ok B → c.Nr c' δ → |g| ≤ B → |g'| ≤ B →
      Good g₀ A g μ (c.C 0) → Good g₀ A g' μ' (c'.C 0) → Near δ g μ (c.C 0) g' μ' (c'.C 0) → ∀ ζ ζ' : 𝔽,
        F.BW n X (fun φ => E.QV j X c g μ (ζ + φ) - E.QV j X c' g' μ' (ζ' + φ)) fun φ =>
          C * (δ + F.PX X (ζ - ζ')) * (1 + F.PX X (ζ - ζ')) ^ e *
            (∏ x ∈ X, F.G x (ζ + φ) + ∏ x ∈ X, F.G x (ζ' + φ)) := by
  set K₀ : ℝ := 2 * Nk * Shape.cPol ΦQ_pol * (1 + 60 * E.h) ^ Shape.dPol ΦQ_pol * (1 + 60 * E.h) with hK₀
  have hh := E.h_pos
  have hK₀0 : 0 ≤ K₀ := by
    have hC : 0 ≤ Shape.cPol ΦQ_pol := (PI_bds.{0, 0} ΦQ_pol).choose_spec.choose_spec.1
    have := Nk_nonneg; positivity
  set d := Shape.dPol ΦQ_pol with hd
  obtain ⟨C, e, hC, h⟩ := MV_diff hB2 2 hg₀ A (C₁ := K₀ * (1 + B) ^ d) (by positivity) d
  refine ⟨2 * C, e, by positivity, ?_⟩
  intro j X c c' g μ g' μ' δ hδ hc hc' hcc hg hg' G1 G1' N1 ζ ζ'
  have hW0 : ∀ φ, 0 ≤ 2 * C * (δ + F.PX X (ζ - ζ')) * (1 + F.PX X (ζ - ζ')) ^ e *
      (∏ x ∈ X, F.G x (ζ + φ) + ∏ x ∈ X, F.G x (ζ' + φ)) := fun φ => by
    have h1 := F.PX_nonneg X (ζ - ζ')
    have h2 := F.prod_G_nonneg X (ζ + φ)
    have h3 := F.prod_G_nonneg X (ζ' + φ)
    positivity
  by_cases hX : IsPoly L j X
  swap
  · simp only [QV, if_neg hX, sub_self]; exact Fld.BW.zero n X hW0
  by_cases h2 : X.card ≤ 2
  swap
  · simp only [QV, if_pos hX, Qf_big (E := E) (by omega : 3 ≤ X.card), zero_mul, sub_self]
    exact Fld.BW.zero n X hW0
  have hA := G1.A_nonneg
  have hθ := θQ_adm (E := E) hL hX hB hc hg
  have hθ' := θQ_adm (E := E) hL hX hB hc' hg'
  have hθθ := θQ_near (E := E) hL hX hδ hc hc' hcc N1.c4
  have hQe : ∀ (c : CW) (g μ : ℝ), c.Ok B → E.QV j X c g μ =
      fun φ => (E.SQ hL j X hX).T (θQ c g) φ * Real.exp (-∑ x ∈ X, E.loc x (cV g μ (c.C 0)) φ) := by
    intro c g μ hc
    funext φ; rw [QV, if_pos hX, Qf_eq hL hX hc g]
  have hnV : ∀ {g μ c : ℝ}, Good g₀ A g μ c → F.NiceN n X fun φ => ∑ x ∈ X, E.loc x (cV g μ c) φ := fun h =>
    Fld.NiceN.sum X fun x hx => (loc_nice hA (h.coef hg₀ x) n).mono (singleton_subset_iff.2 hx)
  have hnQ : F.NiceN n X (E.QV j X c g μ) := by
    rw [hQe c g μ hc]; exact (Shape.nice hθ hB n).mul (hnV G1).neg.exp
  have hnQ' : F.NiceN n X (E.QV j X c' g' μ') := by
    rw [hQe c' g' μ' hc']; exact (Shape.nice hθ' hB n).mul (hnV G1').neg.exp
  refine ⟨(nice_shiftN hnQ ζ).sub (nice_shiftN hnQ' ζ'), fun φ f hf => ?_⟩
  set s := F.PX X (ζ - ζ') with hs
  have hs0 : 0 ≤ s := F.PX_nonneg X _
  set S := E.SQ hL j X hX with hS
  set H : ℂ → ℂ := fun z => S.Tc (θQ c g) (ζ + φ) f z * Complex.exp (-E.VC X g μ (c.C 0) (ζ + φ) f z) -
      S.Tc (θQ c' g') (ζ' + φ) f z * Complex.exp (-E.VC X g' μ' (c'.C 0) (ζ' + φ) f z) with hH
  have hHd : Differentiable ℂ H :=
    ((Shape.Tc_entire hθ hB (ζ + φ) f).mul (VC_entire hg₀ G1 X (ζ + φ) f).neg.cexp).sub
      ((Shape.Tc_entire hθ' hB (ζ' + φ) f).mul (VC_entire hg₀ G1' X (ζ' + φ) f).neg.cexp)
  have hCB : S.CB ≤ K₀ := CB_SQ hL hX h2
  have hCB0 := S.CB_nonneg
  have hb : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖H z‖ ≤ C * (δ + s) * (1 + s) ^ e *
      (∏ x ∈ X, F.G x (ζ + φ) + ∏ x ∈ X, F.G x (ζ' + φ)) := by
    intro z hz
    have hP := F.PX_nonneg X (ζ + φ)
    have hP' := F.PX_nonneg X (ζ' + φ)
    have t1 := Shape.Tc_bds S (θQ c g) (θQ c' g') B δ hB hδ hθ hθ' hθθ (ζ + φ) (ζ' + φ) f hf z hz
    have t2 := Shape.Tc_bds S (θQ c' g') (θQ c' g') B 0 hB le_rfl hθ' hθ'
      (Eventually.of_forall fun a i => by rw [sub_self, abs_zero]) (ζ' + φ) (ζ' + φ) f hf z hz
    have hbase : ∀ {P Y : ℝ}, 0 ≤ P → P ≤ Y → S.CB * (1 + B + P) ^ d ≤ K₀ * (1 + B) ^ d * (1 + Y) ^ d := by
      intro P Y hP hPY
      rw [mul_assoc K₀, ← mul_pow]
      refine mul_le_mul hCB (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity) hK₀0
      nlinarith [mul_nonneg hB (hP.trans hPY)]
    have h3 := h X h2 g μ (c.C 0) g' μ' (c'.C 0) δ hδ G1 G1' N1 (ζ + φ) (ζ' + φ) f hf z hz
      (S.Tc (θQ c g) (ζ + φ) f z) (S.Tc (θQ c' g') (ζ' + φ) f z)
      (t2.1.trans (by rw [add_assoc 1 (F.PX X (ζ + φ))]; exact hbase hP' (by linarith)))
      (t1.2.trans (mul_le_mul_of_nonneg_right (by
        rw [add_assoc (1 + B), add_assoc 1 (F.PX X (ζ + φ))]
        exact hbase (add_nonneg hP hP') le_rfl) (add_nonneg hδ (F.PX_nonneg X _))))
    rw [add_sub_add_right_eq_sub] at h3
    exact h3
  have hj := Jn_entire hHd (by
    have h2 := F.prod_G_nonneg X (ζ + φ)
    have h3 := F.prod_G_nonneg X (ζ' + φ)
    positivity) hb n
  have hl : Fld.ln (fun φ => E.QV j X c g μ (ζ + φ) - E.QV j X c' g' μ' (ζ' + φ)) φ f = fun s : ℝ => H s := by
    funext t
    have e1 := Shape.Tc_real (S := S) (θQ c g) (ζ + φ) f t
    have e2 := Shape.Tc_real (S := S) (θQ c' g') (ζ' + φ) f t
    simp only [hH, VC_real, Fld.ln, hQe c g μ hc, hQe c' g' μ' hc']
    rw [e1, e2]
    simp only [add_assoc]
    push_cast; ring
  rw [hl]
  refine hj.trans (le_of_eq ?_)
  ring

end

end FSp

/-! ### `R` 之差 -/

namespace Fld

/-- 沿 `ψ` 的方向导数。 -/
noncomputable def dir (R : 𝔽 → ℝ) (ψ φ : 𝔽) : ℝ := deriv (fun t : ℝ => R (φ + t • ψ)) 0

/-- `‖R(X)‖⁺ ≤ r`：比 `n` 阶多一个方向导数。 -/
structure BdP (F : Fld 𝔽 L) (n : ℕ) (X : Finset Blk) (R : 𝔽 → ℝ) (r : ℝ) : Prop where
  bd : F.BdN n X R r
  dm : Measurable fun q : 𝔽 × 𝔽 => dir R q.1 q.2
  dbd : ∀ ψ, (∀ x ∈ X, F.p x ψ ≤ 1) → F.BdN n X (dir R ψ) r

lemma dir_smul (R : 𝔽 → ℝ) (c : ℝ) (ψ φ : 𝔽) : dir R (c • ψ) φ = c * dir R ψ φ := by
  have h : (fun t : ℝ => R (φ + t • c • ψ)) = fun t => (fun t : ℝ => R (φ + t • ψ)) (c * t) := by
    funext t; rw [smul_smul, mul_comm]
  have h1 := deriv_comp_mul_left c (fun t : ℝ => R (φ + t • ψ)) 0
  rw [mul_zero, smul_eq_mul] at h1
  rw [dir, h]; exact h1

variable {n : ℕ} {X : Finset Blk} {R : 𝔽 → ℝ} {r : ℝ}

lemma ln_diffR (hR : F.NiceN (n + 1) X R) (φ ψ : 𝔽) : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) fun t : ℝ => R (φ + t • ψ) :=
  Complex.reCLM.contDiff.comp (hR.sm φ ψ)

/-- 微积分基本定理。 -/
lemma ftc (hR : F.NiceN (n + 1) X R) (φ ψ : 𝔽) :
    R (φ + ψ) - R φ = ∫ t in Set.Icc (0 : ℝ) 1, dir R ψ (φ + t • ψ) := by
  have hc := ln_diffR hR φ ψ
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => R (φ + t • ψ)) (dir R ψ (φ + t • ψ)) t := by
    intro t
    have h1 := ((hc.differentiable (by simp)) t).hasDerivAt
    have h2 : dir R ψ (φ + t • ψ) = deriv (fun t : ℝ => R (φ + t • ψ)) t := by
      have h3 : (fun s : ℝ => R (φ + t • ψ + s • ψ)) = fun s => (fun t : ℝ => R (φ + t • ψ)) (t + s) := by
        funext s; simp only [add_smul, add_assoc]
      have h4 := deriv_comp_const_add (fun t : ℝ => R (φ + t • ψ)) t 0
      rw [add_zero] at h4
      rw [dir, h3]; exact h4
    rw [h2]; exact h1
  have hcont : Continuous fun t : ℝ => dir R ψ (φ + t • ψ) := by
    have h1 : (fun t : ℝ => dir R ψ (φ + t • ψ)) = deriv fun t : ℝ => R (φ + t • ψ) :=
      funext fun t => (hd t).deriv.symm
    rw [h1]; exact hc.continuous_deriv (by simp)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hd t)
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  rw [integral_Icc_eq_integral_Ioc, h]; simp

/-- 调节子沿线段的界。 -/
lemma prod_G_seg (X : Finset Blk) (ζ ζ' φ : 𝔽) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∏ x ∈ X, F.G x (ζ + t • (ζ' - ζ) + φ) ≤ ∏ x ∈ X, F.G x (ζ + φ) + ∏ x ∈ X, F.G x (ζ' + φ) := by
  have h2 : ∀ ψ, ∏ x ∈ X, F.G x ψ = Real.exp (∑ x ∈ X, F.Q x ψ) := fun ψ => (Real.exp_sum _ _).symm
  simp only [h2]
  set a := ∑ x ∈ X, F.Q x (ζ + φ)
  set b := ∑ x ∈ X, F.Q x (ζ' + φ)
  have h3 : ∑ x ∈ X, F.Q x (ζ + t • (ζ' - ζ) + φ) ≤ max a b := by
    have h4 : ∑ x ∈ X, F.Q x (ζ + t • (ζ' - ζ) + φ) ≤ (1 - t) * a + t * b := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have h5 := (F.Q_cvx x).2 (Set.mem_univ (ζ + φ)) (Set.mem_univ (ζ' + φ)) (by linarith : 0 ≤ 1 - t) h0 (by ring)
      have h6 : (1 - t) • (ζ + φ) + t • (ζ' + φ) = ζ + t • (ζ' - ζ) + φ := by module
      rw [h6] at h5; simpa only [smul_eq_mul] using h5
    refine h4.trans ?_
    have h7 := mul_le_mul_of_nonneg_left (le_max_left a b) (by linarith : 0 ≤ 1 - t)
    have h8 := mul_le_mul_of_nonneg_left (le_max_right a b) h0
    linarith
  refine (Real.exp_le_exp.2 h3).trans ?_
  rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.exp_pos b]
  · linarith [Real.exp_pos a]

lemma prod_G_cvx (X : Finset Blk) (ζ : 𝔽) : ConvexOn ℝ Set.univ fun φ => ∏ x ∈ X, F.G x (ζ + φ) := by
  have h1 : (fun φ => ∏ x ∈ X, F.G x (ζ + φ)) = fun φ => Real.exp (∑ x ∈ X, F.Q x (ζ + φ)) :=
    funext fun φ => (Real.exp_sum _ _).symm
  rw [h1]
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have h2 : ∑ x ∈ X, F.Q x (ζ + (s • a + t • b)) ≤ s • ∑ x ∈ X, F.Q x (ζ + a) + t • ∑ x ∈ X, F.Q x (ζ + b) := by
    rw [smul_eq_mul, smul_eq_mul, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have h3 := (F.Q_cvx x).2 (Set.mem_univ (ζ + a)) (Set.mem_univ (ζ + b)) hs ht hst
    have h4 : s • (ζ + a) + t • (ζ + b) = ζ + (s • a + t • b) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul]
    rw [h4] at h3; simpa only [smul_eq_mul] using h3
  exact (Real.exp_le_exp.2 h2).trans (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst)

/-- **`R` 之差。** -/
theorem R_diff [MeasurableAdd₂ 𝔽] [MeasurableSMul₂ ℝ 𝔽] (hR : F.NiceN (n + 1) X R) (h : F.BdP n X R r)
    (hr : 0 ≤ r) (ζ ζ' : 𝔽) :
    F.BW n X (fun φ => R (ζ' + φ) - R (ζ + φ)) fun φ =>
      r * F.PX X (ζ' - ζ) * (∏ x ∈ X, F.G x (ζ + φ) + ∏ x ∈ X, F.G x (ζ' + φ)) := by
  set ψ := ζ' - ζ with hψ
  set P := F.PX X ψ with hP
  have hP0 : 0 ≤ P := F.PX_nonneg X ψ
  have hpP : ∀ x ∈ X, F.p x ψ ≤ P := fun x hx =>
    single_le_sum (f := fun x => F.p x ψ) (fun x _ => apply_nonneg _ _) hx
  have hG : ∀ φ, 0 ≤ ∏ x ∈ X, F.G x (ζ + φ) + ∏ x ∈ X, F.G x (ζ' + φ) := fun φ =>
    add_nonneg (F.prod_G_nonneg X _) (F.prod_G_nonneg X _)
  rcases hP0.eq_or_lt with h0 | h0
  · have h1 : (fun φ => R (ζ' + φ) - R (ζ + φ)) = fun _ => 0 := by
      funext φ
      rw [sub_eq_zero]
      refine hR.loc _ _ fun x hx => ?_
      rw [add_sub_add_right_eq_sub]
      exact le_antisymm ((hpP x hx).trans h0.symm.le) (apply_nonneg _ _)
    rw [h1]
    exact BW.zero n X fun φ => mul_nonneg (mul_nonneg hr hP0) (hG φ)
  set ψ' := P⁻¹ • ψ with hψ'
  have hψP : ψ = P • ψ' := by rw [hψ', smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  have hψ1 : ∀ x ∈ X, F.p x ψ' ≤ 1 := fun x hx => by
    rw [hψ', map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0, mul_one]
    exact hpP x hx
  set cl : ℝ → ℝ := fun t => max 0 (min 1 t) with hcl
  have hcm : Measurable cl := measurable_const.max (measurable_const.min measurable_id)
  have hc0 : ∀ t, 0 ≤ cl t := fun t => le_max_left _ _
  have hc1 : ∀ t, cl t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have hfin : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  have hb := h.dbd ψ' hψ1
  have hint := BW.integral (F := F) (n := n) (X := X) (P := (volume : Measure ℝ).restrict (Set.Icc 0 1))
    (a := fun t φ => P * dir R ψ' (ζ + cl t • ψ + φ))
    (W := fun _ φ => r * P * (∏ x ∈ X, F.G x (ζ + φ) + ∏ x ∈ X, F.G x (ζ' + φ)))
    (fun t => by
      have h1 := (BW.shift hb (ζ + cl t • ψ)).smul P
      refine h1.mono fun φ => ?_
      rw [abs_of_nonneg hP0]
      have h2 := prod_G_seg (F := F) X ζ ζ' φ (hc0 t) (hc1 t)
      rw [← hψ] at h2
      calc P * (r * ∏ x ∈ X, F.G x (ζ + cl t • ψ + φ)) = r * P * ∏ x ∈ X, F.G x (ζ + cl t • ψ + φ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hr hP0))
    (by
      have h2 : Measurable fun q : 𝔽 × ℝ => ζ + cl q.2 • ψ + q.1 :=
        (((hcm.comp measurable_snd).smul_const ψ).const_add ζ).add measurable_fst
      exact (h.dm.comp (measurable_const.prodMk h2)).const_mul P)
    (fun φ => integrable_const _)
    (fun _ => ((prod_G_cvx X ζ).add (prod_G_cvx X ζ')).smul (mul_nonneg hr hP0))
  have e1 : (fun φ => ∫ t, P * dir R ψ' (ζ + cl t • ψ + φ) ∂(volume : Measure ℝ).restrict (Set.Icc 0 1)) =
      fun φ => R (ζ' + φ) - R (ζ + φ) := by
    funext φ
    have h1 := ftc hR (ζ + φ) ψ
    rw [show ζ + φ + ψ = ζ' + φ by rw [hψ]; abel] at h1
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have h2 : cl t = t := by
      simp only [hcl]; rw [min_eq_right ht.2, max_eq_right ht.1]
    beta_reduce
    rw [h2, ← dir_smul, ← hψP, show ζ + t • ψ + φ = ζ + φ + t • ψ by abel]
  rw [e1] at hint
  refine hint.mono fun φ => ?_
  rw [integral_const]
  simp

end Fld

end Flow

end ConformalPhi4
