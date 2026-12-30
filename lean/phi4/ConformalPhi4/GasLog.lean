/-
`ln Ξ` 的 Möbius 反演 `ln Ξ_Λ = ∑_Y j_Y`，与 `j_Y` 的界（命题 15.5 的 (15.10)）。
-/
import ConformalPhi4.GasBound

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace GasLog

open Polymer Cluster Extraction Step Jet IterDiff

open Classical in
section

variable {ι : Type*} {T : ι → ι → Prop}

/-- 逐块的对数之和。 -/
noncomputable def Lg (x : Finset ι → ℂ) : List ι → ℂ
  | [] => 0
  | b :: l => Complex.log (x (b :: l).toFinset * (x l.toFinset)⁻¹) + Lg x l

variable {Λ : Finset ι} {D : ℕ} {z : Finset ι → ℝ → ℂ} {ζ : Finset ι → ℝ} {θ : ℝ}

lemma toFinset_erase {b : ι} {l : List ι} (h : (b :: l).Nodup) :
    ((b :: l).toFinset).erase b = l.toFinset := by
  rw [List.toFinset_cons, erase_insert]
  rw [List.mem_toFinset]; exact (List.nodup_cons.1 h).1

lemma Lg_props (h : Hyp T Λ D z ζ θ) : ∀ l : List ι, l.Nodup → l.toFinset ⊆ Λ →
    D2at (fun s => Lg (fun X => Xs T z X s) l) 0 ∧
      J (fun s => Lg (fun X => Xs T z X s) l) 0 ≤ 2 * θ * l.length ∧
      (fun s => Complex.exp (Lg (fun X => Xs T z X s) l)) =ᶠ[𝓝 0] Xs T z l.toFinset
  | [], _, _ => by
    refine ⟨d2at_const 0 0, by simp [Lg], Eventually.of_forall fun s => ?_⟩
    simp only [Lg, Complex.exp_zero, List.toFinset_nil]
    rw [Xs, Xi_empty]
  | b :: l, hn, hl => by
    have hl' : l.toFinset ⊆ Λ := fun x hx => hl (by
      rw [List.mem_toFinset] at hx ⊢; exact List.mem_cons_of_mem _ hx)
    obtain ⟨h1, h2, h3⟩ := Lg_props h l (List.nodup_cons.1 hn).2 hl'
    obtain ⟨g1, g2⟩ := good h (b :: l).toFinset hl
    have g3 := (good h l.toFinset hl').1
    have g4 := g2 b (by simp)
    rw [toFinset_erase hn] at g4
    have hr : D2at (fun s => Xs T z (b :: l).toFinset s * (Xs T z l.toFinset s)⁻¹) 0 :=
      (Xs_d2 h.d2 _).mul ((Xs_d2 h.d2 _).inv g3)
    obtain ⟨k1, k2⟩ := J_log_le hr h.θ_le g4
    refine ⟨k1.add h1, (J_add_le k1 h1).trans ?_, ?_⟩
    · rw [List.length_cons]; push_cast; linarith
    · filter_upwards [h3, (Xs_d2 h.d2 l.toFinset).diff.continuousAt.eventually_ne g3,
        (Xs_d2 h.d2 (b :: l).toFinset).diff.continuousAt.eventually_ne g1] with s h4 h5 h6
      show Complex.exp (Complex.log _ + _) = _
      rw [Complex.exp_add, Complex.exp_log (mul_ne_zero h6 (inv_ne_zero h5)), h4]
      field_simp

/-! ### 块权 -/

/-- 带权的活动度。 -/
noncomputable def wl (lam : ι → ℂ) (z : Finset ι → ℝ → ℂ) (Y : Finset ι) (s : ℝ) : ℂ :=
  (∏ x ∈ Y, lam x) * z Y s

/-- 带权的收敛条件。 -/
structure HypR (T : ι → ι → Prop) (Λ : Finset ι) (D : ℕ) (z : Finset ι → ℝ → ℂ) (ζ : Finset ι → ℝ)
    (θ ρ : ℝ) : Prop where
  refl : ∀ x, T x x
  symm : ∀ x y, T x y → T y x
  deg : ∀ x ∈ Λ, (Λ.filter (T x)).card ≤ D
  d2 : ∀ Y, D2at (z Y) 0
  bd : ∀ Y ⊆ Λ, J (z Y) 0 ≤ ζ Y
  sum : ∀ b ∈ Λ, ∑ Y ∈ Λ.powerset.filter (fun Y => b ∈ Y), (ρ * 2 ^ D) ^ Y.card * ζ Y ≤ θ
  θ_le : θ ≤ 1 / 4
  ρ_gt : 1 < ρ

variable {ρ : ℝ}

lemma HypR.weight (h : HypR T Λ D z ζ θ ρ) {lam : ι → ℂ} (hl : ∀ x, ‖lam x‖ ≤ ρ) :
    Hyp T Λ D (wl lam z) (fun Y => ρ ^ Y.card * ζ Y) θ where
  refl := h.refl
  symm := h.symm
  deg := h.deg
  d2 := fun Y => (d2at_const _ _).mul (h.d2 Y)
  bd := fun Y hY => by
    refine (J_smul_le _ (h.d2 Y)).trans ?_
    refine mul_le_mul ?_ (h.bd Y hY) (J_nonneg _ _) (pow_nonneg (by linarith [h.ρ_gt]) _)
    rw [norm_prod, ← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun x _ => hl x
  sum := fun b hb => by
    refine le_trans (le_of_eq (sum_congr rfl fun Y _ => ?_)) (h.sum b hb)
    rw [mul_pow]; ring
  θ_le := h.θ_le

/-- 单项式。 -/
noncomputable def mon (lam : ι → ℂ) (𝒴 : Finset (Finset ι)) : ℂ := ∏ Y ∈ 𝒴, ∏ x ∈ Y, lam x

lemma mon_diff (lam : ι → ℂ) (a : ι) (𝒴 : Finset (Finset ι)) :
    Differentiable ℂ fun w => mon (Function.update lam a w) 𝒴 := by
  unfold mon
  refine Differentiable.fun_finsetProd fun Y _ => Differentiable.fun_finsetProd fun x _ => ?_
  by_cases h : x = a
  · subst h; simp only [Function.update_self]; exact differentiable_id
  · simp only [Function.update_of_ne h]; exact differentiable_const _

lemma Xs_wl (lam : ι → ℂ) (z : Finset ι → ℝ → ℂ) (X : Finset ι) :
    Xs T (wl lam z) X = fun s => ∑ 𝒴 ∈ fams T X, mon lam 𝒴 * ∏ Y ∈ 𝒴, z Y s := by
  funext s
  unfold Xs Xi wl mon
  exact sum_congr rfl fun 𝒴 _ => prod_mul_distrib

section deriv

variable (hd : ∀ Y, D2at (z Y) 0)

include hd

lemma Xs_ev (lam : ι → ℂ) (X : Finset ι) : deriv (Xs T (wl lam z) X) =ᶠ[𝓝 0] fun s =>
    ∑ 𝒴 ∈ fams T X, mon lam 𝒴 * deriv (fun s => ∏ Y ∈ 𝒴, z Y s) s := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ 𝒴 ∈ fams T X, DifferentiableAt ℝ (fun s => ∏ Y ∈ 𝒴, z Y s) s :=
    (Filter.eventually_all_finset _).2 fun 𝒴 _ => (D2at.prod 𝒴 fun Y _ => hd Y).1
  filter_upwards [h1] with s hs
  rw [Xs_wl]
  exact (HasDerivAt.fun_sum fun 𝒴 h𝒴 => (hs 𝒴 h𝒴).hasDerivAt.const_mul _).deriv

lemma c1_diff (lam : ι → ℂ) (a : ι) (X : Finset ι) :
    Differentiable ℂ fun w => deriv (Xs T (wl (Function.update lam a w) z) X) 0 := by
  have h1 : ∀ w, deriv (Xs T (wl (Function.update lam a w) z) X) 0 = _ := fun w =>
    (Xs_ev hd (Function.update lam a w) X).eq_of_nhds
  simp only [h1]
  exact Differentiable.fun_sum fun 𝒴 _ => (mon_diff lam a 𝒴).mul_const _

lemma c2_diff (lam : ι → ℂ) (a : ι) (X : Finset ι) :
    Differentiable ℂ fun w => deriv (deriv (Xs T (wl (Function.update lam a w) z) X)) 0 := by
  have h1 : ∀ w, deriv (deriv (Xs T (wl (Function.update lam a w) z) X)) 0 =
      ∑ 𝒴 ∈ fams T X, mon (Function.update lam a w) 𝒴 *
        deriv (deriv fun s => ∏ Y ∈ 𝒴, z Y s) 0 := fun w => by
    rw [(Xs_ev hd (Function.update lam a w) X).deriv_eq]
    exact (HasDerivAt.fun_sum fun 𝒴 _ =>
      ((D2at.prod 𝒴 fun Y _ => hd Y).2.hasDerivAt.const_mul _)).deriv
  simp only [h1]
  exact Differentiable.fun_sum fun 𝒴 _ => (mon_diff lam a 𝒴).mul_const _

end deriv

lemma c0_diff (lam : ι → ℂ) (a : ι) (X : Finset ι) :
    Differentiable ℂ fun w => Xs T (wl (Function.update lam a w) z) X 0 := by
  simp only [Xs_wl]
  exact Differentiable.fun_sum fun 𝒴 _ => (mon_diff lam a 𝒴).mul_const _

/-- 对数在 `s = 0` 处对块权解析。 -/
lemma Lg_diffOn (h : HypR T Λ D z ζ θ ρ) {lam : ι → ℂ} (hl : ∀ x, ‖lam x‖ ≤ ρ) (a : ι) :
    ∀ l : List ι, l.Nodup → l.toFinset ⊆ Λ → DifferentiableOn ℂ
      (fun w => Lg (fun X => Xs T (wl (Function.update lam a w) z) X 0) l) (Metric.ball 0 ρ)
  | [], _, _ => differentiableOn_const _
  | b :: l, hn, hlΛ => by
    have hl' : l.toFinset ⊆ Λ := fun x hx => hlΛ (by
      rw [List.mem_toFinset] at hx ⊢; exact List.mem_cons_of_mem _ hx)
    have h1 := Lg_diffOn h hl a l (List.nodup_cons.1 hn).2 hl'
    have hw : ∀ w ∈ Metric.ball (0 : ℂ) ρ, ∀ x, ‖Function.update lam a w x‖ ≤ ρ := fun w hw =>
      upd_le hl (mem_ball_zero_iff.1 hw).le
    have hne : ∀ w ∈ Metric.ball (0 : ℂ) ρ, Xs T (wl (Function.update lam a w) z) l.toFinset 0 ≠ 0 :=
      fun w hw' => (good (h.weight (hw w hw')) l.toFinset hl').1
    refine DifferentiableOn.fun_add (DifferentiableOn.clog ?_ fun w hw' => ?_) h1
    · exact (c0_diff lam a _).differentiableOn.fun_mul ((c0_diff lam a _).differentiableOn.fun_inv hne)
    · have h2 := (good (h.weight (hw w hw')) (b :: l).toFinset hlΛ).2 b (by simp)
      rw [toFinset_erase hn] at h2
      have h3 := (norm_le_J _ _).trans h2
      set r := Xs T (wl (Function.update lam a w) z) (b :: l).toFinset 0 *
        (Xs T (wl (Function.update lam a w) z) l.toFinset 0)⁻¹ with hr
      have h4 : r = 1 + (r - 1) := by ring
      rw [h4]
      exact Complex.mem_slitPlane_of_norm_lt_one (by have := h.θ_le; linarith)

/-- 对数的三个分量对块权解析且有界。 -/
lemma Lg_AnB (h : HypR T Λ D z ζ θ ρ) {l : List ι} (hn : l.Nodup) (hl : l.toFinset ⊆ Λ) :
    AnB (fun lam => Lg (fun X => Xs T (wl lam z) X 0) l) ρ (2 * θ * l.length) ∧
    AnB (fun lam => deriv (fun s => Lg (fun X => Xs T (wl lam z) X s) l) 0) ρ (2 * θ * l.length) ∧
    AnB (fun lam => deriv (deriv fun s => Lg (fun X => Xs T (wl lam z) X s) l) 0) ρ
      (2 * (2 * θ * l.length)) := by
  have hP := fun (lam : ι → ℂ) (hlam : ∀ x, ‖lam x‖ ≤ ρ) => Lg_props (h.weight hlam) l hn hl
  have hne := fun (lam : ι → ℂ) (hlam : ∀ x, ‖lam x‖ ≤ ρ) => (good (h.weight hlam) l.toFinset hl).1
  -- 导数的公式
  have e1 : ∀ lam : ι → ℂ, (∀ x, ‖lam x‖ ≤ ρ) →
      deriv (fun s => Lg (fun X => Xs T (wl lam z) X s) l) 0 =
        deriv (Xs T (wl lam z) l.toFinset) 0 * (Xs T (wl lam z) l.toFinset 0)⁻¹ := by
    intro lam hlam
    obtain ⟨h1, _, h3⟩ := hP lam hlam
    have h4 := deriv_cexp h1
    rw [h3.deriv_eq, h3.eq_of_nhds] at h4
    have := hne lam hlam
    rw [h4]; field_simp
  have e2 : ∀ lam : ι → ℂ, (∀ x, ‖lam x‖ ≤ ρ) →
      deriv (deriv fun s => Lg (fun X => Xs T (wl lam z) X s) l) 0 =
        deriv (deriv (Xs T (wl lam z) l.toFinset)) 0 * (Xs T (wl lam z) l.toFinset 0)⁻¹ -
          (deriv (Xs T (wl lam z) l.toFinset) 0 * (Xs T (wl lam z) l.toFinset 0)⁻¹) ^ 2 := by
    intro lam hlam
    obtain ⟨h1, _, h3⟩ := hP lam hlam
    have h4 := deriv2_cexp h1
    rw [h3.deriv.deriv_eq, h3.eq_of_nhds, e1 lam hlam] at h4
    have := hne lam hlam
    rw [h4]; field_simp; ring
  have hball : ∀ {lam : ι → ℂ}, (∀ x, ‖lam x‖ ≤ ρ) → ∀ a, ∀ w ∈ Metric.ball (0 : ℂ) ρ,
      ∀ x, ‖Function.update lam a w x‖ ≤ ρ := fun hlam a w hw =>
    upd_le hlam (mem_ball_zero_iff.1 hw).le
  have hinv : ∀ {lam : ι → ℂ}, (∀ x, ‖lam x‖ ≤ ρ) → ∀ a, DifferentiableOn ℂ
      (fun w => (Xs T (wl (Function.update lam a w) z) l.toFinset 0)⁻¹) (Metric.ball 0 ρ) :=
    fun {lam} hlam a => (c0_diff lam a _).differentiableOn.fun_inv fun w hw => hne _ (hball hlam a w hw)
  refine ⟨⟨fun lam hlam a => Lg_diffOn h hlam a l hn hl, fun lam hlam =>
      (norm_le_J _ _).trans (hP lam hlam).2.1⟩, ⟨fun lam hlam a => ?_, fun lam hlam =>
      (norm_deriv_le_J _ _).trans (hP lam hlam).2.1⟩, ⟨fun lam hlam a => ?_, fun lam hlam =>
      (norm_deriv2_le_J _ _).trans (mul_le_mul_of_nonneg_left (hP lam hlam).2.1 (by norm_num))⟩⟩
  · refine DifferentiableOn.congr ((c1_diff h.d2 lam a l.toFinset).differentiableOn.fun_mul
      (hinv hlam a)) fun w hw => e1 _ (hball hlam a w hw)
  · refine DifferentiableOn.congr (((c2_diff h.d2 lam a l.toFinset).differentiableOn.fun_mul
      (hinv hlam a)).fun_sub (((c1_diff h.d2 lam a l.toFinset).differentiableOn.fun_mul
      (hinv hlam a)).fun_pow 2)) fun w hw => e2 _ (hball hlam a w hw)

end

end GasLog

end ConformalPhi4
