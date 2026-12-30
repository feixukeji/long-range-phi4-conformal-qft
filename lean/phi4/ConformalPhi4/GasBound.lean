/-
硬核聚合物气体的对数（命题 15.5 的“末端”），不用团展开。

活动度 `z_Y(s)` 沿直线取射流范数。`∑_{Y ∋ b} (2^D)^{|Y|} ‖z_Y‖ ≤ θ < 1/4` 时，逐块去掉的比值
`Ξ_X / Ξ_{X ∖ b}` 与 1 之差的射流 `≤ θ`；给每个块一个复权 `λ_x`，对数对 `λ` 逐变量解析，于是
Möbius 反演的每一项由逐变量 Schwarz 引理得到因子 `(2/ρ)^{|Y|}`。
-/
import ConformalPhi4.GasRec
import ConformalPhi4.AltExp
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Jet

variable {g : ℝ → ℂ} {t : ℝ}

/-- 对数的射流。 -/
lemma J_log_le (hg : D2at g t) {θ : ℝ} (hθ : θ ≤ 1 / 4) (h : J (fun s => g s - 1) t ≤ θ) :
    D2at (fun s => Complex.log (g s)) t ∧ J (fun s => Complex.log (g s)) t ≤ 2 * θ := by
  set u : ℝ → ℂ := fun s => g s - 1 with hu
  have hud : D2at u t := hg.sub (d2at_const 1 t)
  have hu1 : ‖u t‖ ≤ 1 / 4 := (norm_le_J u t).trans (h.trans hθ)
  have hslit : g t ∈ Complex.slitPlane := by
    have h1 : g t = 1 + u t := by simp [hu]
    rw [h1]; exact Complex.mem_slitPlane_of_norm_lt_one (by linarith)
  have h0 : g t ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hev : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s => Complex.log (g s)) ((g s)⁻¹ * deriv g s) s := by
    have h1 : ∀ᶠ s in 𝓝 t, g s ∈ Complex.slitPlane :=
      hg.diff.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)
    filter_upwards [hg.1, h1] with s h2 h3
    have h4 := h2.hasDerivAt.clog_real h3
    rwa [div_eq_inv_mul] at h4
  have hd1 : deriv (fun s => Complex.log (g s)) =ᶠ[𝓝 t] fun s => (g s)⁻¹ * deriv g s :=
    hev.mono fun s hs => hs.deriv
  have hinv := hg.inv h0
  refine ⟨⟨hev.mono fun s hs => hs.differentiableAt,
    (hinv.diff.fun_mul hg.2).congr_of_eventuallyEq hd1⟩, ?_⟩
  have e1 : deriv (fun s => Complex.log (g s)) t = (g t)⁻¹ * deriv g t := hd1.eq_of_nhds
  have e2 : deriv (deriv fun s => Complex.log (g s)) t =
      (g t)⁻¹ * deriv (deriv g) t - ((g t)⁻¹ * deriv g t) * ((g t)⁻¹ * deriv g t) := by
    rw [hd1.deriv_eq, deriv_fun_mul hinv.diff hg.2, (deriv_inv_ev hg h0).eq_of_nhds]; ring
  have du1 : deriv u = deriv g := by funext s; simp [hu]
  have hinv1 : ‖(g t)⁻¹‖ ≤ 4 / 3 := by
    have h1 : 3 / 4 ≤ ‖g t‖ := by
      have h2 := norm_sub_norm_le (1 : ℂ) (-u t)
      rw [norm_neg, norm_one, sub_neg_eq_add] at h2
      have h3 : 1 + u t = g t := by simp [hu]
      rw [h3] at h2; linarith
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hlog : ‖Complex.log (g t)‖ ≤ 3 / 2 * ‖u t‖ := by
    have h1 : g t = 1 + u t := by simp [hu]
    rw [h1]; exact Complex.norm_log_one_add_half_le_self (by linarith)
  have hJ : ‖u t‖ + ‖deriv g t‖ + ‖deriv (deriv g) t‖ / 2 ≤ θ := by
    have := h; rwa [J, du1] at this
  rw [J, e1, e2]
  have n0 := norm_nonneg (u t)
  have n1 := norm_nonneg (deriv g t)
  have n2 := norm_nonneg (deriv (deriv g) t)
  have hA : ‖(g t)⁻¹ * deriv g t‖ ≤ 4 / 3 * ‖deriv g t‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hinv1 n1
  have hB : ‖(g t)⁻¹ * deriv (deriv g) t‖ ≤ 4 / 3 * ‖deriv (deriv g) t‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hinv1 n2
  have hC := norm_sub_le ((g t)⁻¹ * deriv (deriv g) t) ((g t)⁻¹ * deriv g t * ((g t)⁻¹ * deriv g t))
  rw [norm_mul ((g t)⁻¹ * deriv g t)] at hC
  have hD : ‖(g t)⁻¹ * deriv g t‖ * ‖(g t)⁻¹ * deriv g t‖ ≤ 4 / 9 * ‖deriv g t‖ := by
    have h1 : ‖deriv g t‖ ≤ 1 / 4 := by linarith
    have h2 := norm_nonneg ((g t)⁻¹ * deriv g t)
    calc _ ≤ (4 / 3 * ‖deriv g t‖) * (4 / 3 * ‖deriv g t‖) := mul_le_mul hA hA h2 (by positivity)
      _ ≤ _ := by nlinarith
  linarith

end Jet

namespace GasLog

open Polymer Cluster Extraction Step Jet IterDiff

open Classical in
section

variable {ι : Type*} {T : ι → ι → Prop}

/-- `s` 处的 `Ξ_X`。 -/
noncomputable def Xs (T : ι → ι → Prop) (z : Finset ι → ℝ → ℂ) (X : Finset ι) (s : ℝ) : ℂ :=
  Xi T (fun Y => z Y s) X

lemma Xs_d2 {z : Finset ι → ℝ → ℂ} (hz : ∀ Y, D2at (z Y) 0) (X : Finset ι) : D2at (Xs T z X) 0 := by
  unfold Xs Xi
  exact D2at.sum _ fun 𝒴 _ => D2at.prod _ fun Y _ => hz Y

/-- 收敛条件。 -/
structure Hyp (T : ι → ι → Prop) (Λ : Finset ι) (D : ℕ) (z : Finset ι → ℝ → ℂ) (ζ : Finset ι → ℝ)
    (θ : ℝ) : Prop where
  refl : ∀ x, T x x
  symm : ∀ x y, T x y → T y x
  deg : ∀ x ∈ Λ, (Λ.filter (T x)).card ≤ D
  d2 : ∀ Y, D2at (z Y) 0
  bd : ∀ Y ⊆ Λ, J (z Y) 0 ≤ ζ Y
  sum : ∀ b ∈ Λ, ∑ Y ∈ Λ.powerset.filter (fun Y => b ∈ Y), (2 ^ D) ^ Y.card * ζ Y ≤ θ
  θ_le : θ ≤ 1 / 4

variable {Λ : Finset ι} {D : ℕ} {z : Finset ι → ℝ → ℂ} {ζ : Finset ι → ℝ} {θ : ℝ}

/-- 去掉一个块的比值。 -/
def Good (T : ι → ι → Prop) (z : Finset ι → ℝ → ℂ) (θ : ℝ) (X : Finset ι) : Prop :=
  Xs T z X 0 ≠ 0 ∧ ∀ b ∈ X, J (fun s => Xs T z X s * (Xs T z (X.erase b) s)⁻¹ - 1) 0 ≤ θ

/-- 去掉若干块的比值。 -/
lemma good_ratio (h : Hyp T Λ D z ζ θ) (A : Finset ι) : ∀ X, A ⊆ X → (∀ X' ⊆ X, Good T z θ X') →
    J (fun s => Xs T z (X \ A) s * (Xs T z X s)⁻¹) 0 ≤ 2 ^ A.card := by
  induction A using Finset.induction_on with
  | empty =>
    intro X _ hX
    have h1 : (fun s => Xs T z (X \ ∅) s * (Xs T z X s)⁻¹) =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
      filter_upwards [(Xs_d2 h.d2 X).diff.continuousAt.eventually_ne (hX X subset_rfl).1] with s hs
      rw [sdiff_empty, mul_inv_cancel₀ hs]
    rw [J_congr h1, J_const, norm_one, card_empty, pow_zero]
  | insert a A ha ih =>
    intro X hAX hX
    have haX : a ∈ X := hAX (mem_insert_self _ _)
    set X' := X.erase a with hX'
    have hX'X : X' ⊆ X := erase_subset _ _
    have h1 := ih X' (fun x hx => mem_erase.2 ⟨fun he => ha (he ▸ hx), hAX (mem_insert_of_mem hx)⟩)
      fun X'' hX'' => hX X'' (hX''.trans hX'X)
    obtain ⟨g1, g2⟩ := hX X subset_rfl
    have g3 := (hX X' hX'X).1
    have hr : D2at (fun s => Xs T z X s * (Xs T z X' s)⁻¹) 0 :=
      (Xs_d2 h.d2 X).mul ((Xs_d2 h.d2 X').inv g3)
    obtain ⟨h2, h3⟩ := J_inv_le hr (by linarith [h.θ_le]) (g2 a haX)
    have h4 : J (fun s => (Xs T z X s * (Xs T z X' s)⁻¹)⁻¹) 0 ≤ 2 := by
      refine h3.trans ?_
      rw [inv_le_comm₀ (by linarith [h.θ_le]) (by norm_num)]
      linarith [h.θ_le]
    have h5 : (fun s => Xs T z (X \ insert a A) s * (Xs T z X s)⁻¹) =ᶠ[𝓝 0]
        fun s => (Xs T z (X' \ A) s * (Xs T z X' s)⁻¹) * (Xs T z X s * (Xs T z X' s)⁻¹)⁻¹ := by
      filter_upwards [(Xs_d2 h.d2 X').diff.continuousAt.eventually_ne g3] with s hs
      have h6 : X \ insert a A = X' \ A := by
        ext x; simp only [hX', Finset.mem_sdiff, mem_insert, mem_erase]; tauto
      rw [h6, mul_inv, inv_inv]; field_simp
    rw [J_congr h5, card_insert_of_notMem ha, pow_succ]
    refine (J_mul_le ((Xs_d2 h.d2 _).mul ((Xs_d2 h.d2 X').inv g3)) (hr.inv h2)).trans ?_
    exact mul_le_mul h1 h4 (J_nonneg _ _) (by positivity)

/-- **比值的界。** -/
theorem good (h : Hyp T Λ D z ζ θ) (X : Finset ι) : X ⊆ Λ → Good T z θ X := by
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hXΛ
    have key : ∀ b ∈ X, J (fun s => Xs T z X s * (Xs T z (X.erase b) s)⁻¹ - 1) 0 ≤ θ := by
      intro b hb
      set X0 := X.erase b with hX0
      have hsub : X0 ⊂ X := erase_ssubset hb
      have hg0 : ∀ X' ⊆ X0, Good T z θ X' := fun X' hX' =>
        ih X' (lt_of_le_of_lt hX' hsub) ((hX'.trans hsub.subset).trans hXΛ)
      have g3 := (hg0 X0 subset_rfl).1
      have h1 : (fun s => Xs T z X s * (Xs T z X0 s)⁻¹ - 1) =ᶠ[𝓝 0] fun s =>
          ∑ Y ∈ X.powerset.filter (fun Y => b ∈ Y),
            z Y s * (Xs T z (off T X Y) s * (Xs T z X0 s)⁻¹) := by
        filter_upwards [(Xs_d2 h.d2 X0).diff.continuousAt.eventually_ne g3] with s hs
        have h2 := Xi_rec h.refl h.symm (fun Y => z Y s) hb
        have h3 : Xs T z X s = Xs T z X0 s + ∑ Y ∈ X.powerset.filter (fun Y => b ∈ Y),
            z Y s * Xs T z (off T X Y) s := h2
        rw [h3, add_mul, mul_inv_cancel₀ hs, add_sub_cancel_left, sum_mul]
        exact sum_congr rfl fun Y _ => mul_assoc _ _ _
      rw [J_congr h1]
      have hd : ∀ Y, D2at (fun s => Xs T z (off T X Y) s * (Xs T z X0 s)⁻¹) 0 := fun Y =>
        (Xs_d2 h.d2 _).mul ((Xs_d2 h.d2 X0).inv g3)
      refine (J_sum_le _ fun Y _ => (h.d2 Y).mul (hd Y)).trans ?_
      refine le_trans (sum_le_sum fun Y hY => ?_) ((sum_le_sum_of_subset_of_nonneg ?_ ?_).trans
        (h.sum b (hXΛ hb)))
      · obtain ⟨h4, h5⟩ := mem_filter.1 hY
        have hYX := mem_powerset.1 h4
        have hYΛ := hYX.trans hXΛ
        set A := X0.filter fun x => ∃ y ∈ Y, T y x with hA
        have h6 : off T X Y = X0 \ A := by
          ext x
          simp only [off, hA, mem_filter, Finset.mem_sdiff, not_and, not_exists, hX0, mem_erase]
          constructor
          · rintro ⟨h7, h8⟩
            have h9 : x ≠ b := fun he => h8 b h5 (he ▸ h.refl b)
            exact ⟨⟨h9, h7⟩, fun _ y hy ht => h8 y hy ht⟩
          · rintro ⟨h7, h8⟩
            exact ⟨h7.2, fun y hy ht => h8 h7 y hy ht⟩
        have h7 : A.card ≤ D * Y.card := by
          have h8 : A ⊆ Y.biUnion fun y => Λ.filter (T y) := by
            intro x hx
            obtain ⟨h9, y, hy, hyx⟩ := mem_filter.1 hx
            exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨hXΛ (hsub.subset h9), hyx⟩⟩
          rw [mul_comm]
          exact (card_le_card h8).trans (card_biUnion_le_card_mul _ _ _ fun y hy =>
            h.deg y (hYΛ hy))
        have h8 := good_ratio h A X0 (filter_subset _ _) hg0
        rw [← h6] at h8
        calc _ ≤ J (z Y) 0 * J (fun s => Xs T z (off T X Y) s * (Xs T z X0 s)⁻¹) 0 :=
              J_mul_le (h.d2 Y) (hd Y)
          _ ≤ ζ Y * 2 ^ A.card := mul_le_mul (h.bd Y hYΛ) h8 (J_nonneg _ _)
              ((J_nonneg _ _).trans (h.bd Y hYΛ))
          _ ≤ ζ Y * (2 ^ D) ^ Y.card := by
              rw [← pow_mul]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h7)
                ((J_nonneg _ _).trans (h.bd Y hYΛ))
          _ = _ := mul_comm _ _
      · intro Y hY
        obtain ⟨h4, h5⟩ := mem_filter.1 hY
        exact mem_filter.2 ⟨mem_powerset.2 ((mem_powerset.1 h4).trans hXΛ), h5⟩
      · intro Y hY _
        exact mul_nonneg (by positivity)
          ((J_nonneg _ _).trans (h.bd Y (mem_powerset.1 (mem_filter.1 hY).1)))
    refine ⟨?_, key⟩
    rcases X.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · rw [Xs, Xi_empty]; exact one_ne_zero
    · intro h0
      have h1 := (norm_le_J _ _).trans (key b hb)
      rw [h0, zero_mul, zero_sub, norm_neg, norm_one] at h1
      linarith [h.θ_le]

end

end GasLog

end ConformalPhi4
