/-
`M e^{-V}` 对系数与场的 Lipschitz 估计；由此得 `P(Δ, ζ, φ)` 与 `e^{-Ṽ}` 的两组数据之差的界。
-/
import ConformalPhi4.LocBd
import ConformalPhi4.StepEst

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

/-- 势的系数在稳定的范围内。 -/
structure Good (g₀ A g μ c : ℝ) : Prop where
  lo : g₀ ≤ g
  hi : g ≤ A
  c2 : |μ - 6 * g * c| ≤ A
  c0 : |3 * g * c ^ 2 - μ * c| ≤ A

/-- 两组势的系数之差。 -/
structure Near (δ g μ c g' μ' c' : ℝ) : Prop where
  c4 : |g - g'| ≤ δ
  c2 : |(μ - 6 * g * c) - (μ' - 6 * g' * c')| ≤ δ
  c0 : |(3 * g * c ^ 2 - μ * c) - (3 * g' * c' ^ 2 - μ' * c')| ≤ δ

namespace FSp

variable {E : FSp F} {g₀ A : ℝ}

lemma _root_.ConformalPhi4.Flow.Good.A_nonneg {g μ c : ℝ} (h : Good g₀ A g μ c) : 0 ≤ A := (abs_nonneg _).trans h.c2

lemma _root_.ConformalPhi4.Flow.Good.coef {g μ c : ℝ} (hg₀ : 0 < g₀) (h : Good g₀ A g μ c) (x : Blk) :
    Coef x (cV g μ c) A :=
  cV_coef h.A_nonneg (by rw [abs_of_pos (hg₀.trans_le h.lo)]; exact h.hi) h.c2 h.c0

lemma near_cV {δ g μ c g' μ' c' : ℝ} (hδ : 0 ≤ δ) (h : Near δ g μ c g' μ' c') (y : E3) (i : Fin 6) :
    |cV g μ c y i - cV g' μ' c' y i| ≤ δ := by
  fin_cases i
  · exact h.c4
  · exact h.c2
  · show |(0 : ℝ) - 0| ≤ δ; rwa [sub_zero, abs_zero]
  · show |(0 : ℝ) - 0| ≤ δ; rwa [sub_zero, abs_zero]
  · show |(0 : ℝ) - 0| ≤ δ; rwa [sub_zero, abs_zero]
  · exact h.c0

/-- 局部形状的界中的常数与块无关。 -/
lemma CB_loc (E : FSp F) (x x' : Blk) : (E.locS x).CB = (E.locS x').CB := by
  have h : ∀ x, (E.locS x).CB = 1 * Shape.cPol ΦL_pol * (1 + E.h + 2 * E.h * 1) ^ Shape.dPol ΦL_pol *
      (1 + E.h + 2 * E.h * 1) := by
    intro x
    unfold Shape.CB
    have h1 : ∫ a, (E.locS x).κ a ∂(E.locS x).m = 1 := by
      show ∫ _y in cb x, (1 : ℝ) = 1
      rw [integral_const]; simp
    rw [h1]
    simp only [card_singleton, Nat.cast_one]
    rfl
  rw [h x, h x']

lemma dB_loc (E : FSp F) (x x' : Blk) : (E.locS x).dB = (E.locS x').dB := rfl

/-- 局部泛函的常数。 -/
noncomputable def CL (E : FSp F) : ℝ := (E.locS ⟨0, 0⟩).CB

noncomputable def dL (E : FSp F) : ℕ := (E.locS ⟨0, 0⟩).dB

lemma CL_nonneg (E : FSp F) : 0 ≤ E.CL := Shape.CB_nonneg _

/-- 局部泛函的 Lipschitz 界。 -/
theorem locC_bds {x : Blk} {a a' : E3 → Fin 6 → ℝ} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (ha : Coef x a B)
    (ha' : Coef x a' B) (haa : ∀ y ∈ cb x, ∀ i, |a y i - a' y i| ≤ δ) (φ φ' f : 𝔽) (hf : F.p x f ≤ 1) (z : ℂ)
    (hz : ‖z‖ ≤ 2) :
    ‖E.locC x a φ f z‖ ≤ E.CL * (1 + B + F.p x φ) ^ E.dL ∧ ‖E.locC x a φ f z - E.locC x a' φ' f z‖ ≤
      E.CL * (1 + B + F.p x φ + F.p x φ') ^ E.dL * (δ + F.p x (φ - φ')) := by
  have h1 := (E.locS x).Tc_bds (fun y => ext (a y)) (fun y => ext (a' y)) B δ hB hδ (ha.adm hB) (ha'.adm hB)
    ((ae_restrict_iff' (cb_meas x)).2 (Eventually.of_forall fun y hy i => ext_sub_le hδ (haa y hy) i)) φ φ' f
    (fun x' hx' => by rw [mem_singleton.1 hx']; exact hf) z hz
  simp only [Fld.PX, sum_singleton] at h1
  rw [CB_loc E x ⟨0, 0⟩, dB_loc E x ⟨0, 0⟩] at h1
  exact h1

/-- 块集上的势（复化）。 -/
noncomputable def VC (E : FSp F) (X : Finset Blk) (g μ c : ℝ) (φ f : 𝔽) (z : ℂ) : ℂ :=
  ∑ x ∈ X, E.locC x (cV g μ c) φ f z

lemma p_le_PX {X : Finset Blk} {x : Blk} (hx : x ∈ X) (φ : 𝔽) : F.p x φ ≤ F.PX X φ :=
  single_le_sum (f := fun x => F.p x φ) (fun x _ => apply_nonneg _ _) hx

/-- **`M e^{-V}` 之差。** -/
theorem MV_diff (hB : E.B2) (N : ℕ) (hg₀ : 0 < g₀) (A : ℝ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (d : ℕ) :
    ∃ C : ℝ, ∃ e : ℕ, 0 ≤ C ∧ ∀ X : Finset Blk, X.card ≤ N → ∀ (g μ c g' μ' c' δ : ℝ), 0 ≤ δ →
      Good g₀ A g μ c → Good g₀ A g' μ' c' → Near δ g μ c g' μ' c' →
      ∀ (φ φ' f : 𝔽), (∀ x ∈ X, F.p x f ≤ 1) → ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ M M' : ℂ,
        ‖M'‖ ≤ C₁ * (1 + F.PX X φ + F.PX X φ') ^ d →
        ‖M - M'‖ ≤ C₁ * (1 + F.PX X φ + F.PX X φ') ^ d * (δ + F.PX X (φ - φ')) →
        ‖M * Complex.exp (-E.VC X g μ c φ f z) - M' * Complex.exp (-E.VC X g' μ' c' φ' f z)‖ ≤
          C * (δ + F.PX X (φ - φ')) * (1 + F.PX X (φ - φ')) ^ e * (∏ x ∈ X, F.G x φ + ∏ x ∈ X, F.G x φ') := by
  set c₁ := g₀ / 2 * E.h ^ 4 with hc₁
  have hc₁0 : 0 < c₁ := by have := E.h_pos; positivity
  set η := min c₁ 1 with hη
  have hη0 : 0 < η := lt_min hc₁0 one_pos
  set D₁ : ℝ := C₁ + N * (E.CL * (1 + |A|) ^ E.dL) with hD₁
  have hCL := E.CL_nonneg
  have hD₁0 : 0 ≤ D₁ := by positivity
  set D := d + E.dL with hD
  obtain ⟨C₂, hC₂, habs⟩ := absorbX hB (2 * D) hη0 N
  set C₀ : ℝ := N * |Cst A g₀ E.h| with hC₀
  refine ⟨(D₁ + D₁ ^ 2) * 2 ^ (2 * D) * Real.exp C₀ * C₂, 2 * D, by positivity, ?_⟩
  intro X hX g μ c g' μ' c' δ hδ hG hG' hN φ φ' f hf z hz M M' hM' hMM
  have hA := hG.A_nonneg
  have hP := F.PX_nonneg X φ
  have hP' := F.PX_nonneg X φ'
  have hs := F.PX_nonneg X (φ - φ')
  set Y := 1 + F.PX X φ + F.PX X φ' with hY
  have hY1 : 1 ≤ Y := by rw [hY]; linarith
  have htri : ∀ ψ ψ' : 𝔽, F.PX X ψ ≤ F.PX X ψ' + F.PX X (ψ - ψ') := by
    intro ψ ψ'
    rw [Fld.PX, Fld.PX, Fld.PX, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := map_add_le_add (F.p x) ψ' (ψ - ψ')
    rwa [add_sub_cancel] at this
  have hsym : F.PX X (φ' - φ) = F.PX X (φ - φ') := sum_congr rfl fun x _ => map_sub_rev _ _ _
  have hlow : ∀ {g μ c : ℝ} (ψ : 𝔽), Good g₀ A g μ c →
      (-E.VC X g μ c ψ f z).re ≤ C₀ - c₁ * E.qX X ψ := by
    intro g μ c ψ h
    rw [Complex.neg_re, VC, Complex.re_sum]
    have h1 : c₁ * E.qX X ψ - C₀ ≤ ∑ x ∈ X, (E.locC x (cV g μ c) ψ f z).re := by
      have h2 : c₁ * E.qX X ψ - X.card * |Cst A g₀ E.h| ≤ ∑ x ∈ X, (E.locC x (cV g μ c) ψ f z).re := by
        rw [qX, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
        refine sum_le_sum fun x hx => ?_
        have h3 := stab (E := E) hg₀ h.lo h.hi h.c2 h.c0 (φ := ψ) (hf x hx) hz
        have := le_abs_self (Cst A g₀ E.h)
        rw [← hc₁] at h3; linarith
      have h4 : (X.card : ℝ) * |Cst A g₀ E.h| ≤ C₀ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (abs_nonneg _)
      linarith
    linarith
  have hAA : ‖-E.VC X g μ c φ f z - -E.VC X g' μ' c' φ' f z‖ ≤ D₁ * Y ^ D * (δ + F.PX X (φ - φ')) := by
    rw [neg_sub_neg, ← norm_neg, neg_sub, VC, VC, ← sum_sub_distrib]
    have h1 : ∀ x ∈ X, ‖E.locC x (cV g μ c) φ f z - E.locC x (cV g' μ' c') φ' f z‖ ≤
        E.CL * (1 + |A|) ^ E.dL * Y ^ D * (δ + F.PX X (φ - φ')) := by
      intro x hx
      have h2 := (locC_bds (E := E) hA hδ (hG.coef hg₀ x) (hG'.coef hg₀ x)
        (fun y _ i => near_cV hδ hN y i) φ φ' f (hf x hx) z hz).2
      refine h2.trans ?_
      have h3 := p_le_PX (F := F) hx φ
      have h4 := p_le_PX (F := F) hx φ'
      have h5 := p_le_PX (F := F) hx (φ - φ')
      have h6 : 0 ≤ F.p x φ := apply_nonneg _ _
      have h7 : 0 ≤ F.p x φ' := apply_nonneg _ _
      have h8 : 1 + A + F.p x φ + F.p x φ' ≤ (1 + |A|) * Y := by
        rw [abs_of_nonneg hA, hY]; nlinarith [mul_nonneg hA hP, mul_nonneg hA hP']
      have h9 : (1 + A + F.p x φ + F.p x φ') ^ E.dL ≤ (1 + |A|) ^ E.dL * Y ^ D := by
        refine (pow_le_pow_left₀ (by positivity) h8 _).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY1 (by omega)) (by positivity)
      have h10 : 0 ≤ F.p x (φ - φ') := apply_nonneg _ _
      calc _ ≤ E.CL * ((1 + |A|) ^ E.dL * Y ^ D) * (δ + F.PX X (φ - φ')) := by gcongr
        _ = _ := by ring
    refine (norm_sum_le_of_le _ h1).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h2 : (X.card : ℝ) * (E.CL * (1 + |A|) ^ E.dL * Y ^ D * (δ + F.PX X (φ - φ'))) ≤
        N * (E.CL * (1 + |A|) ^ E.dL * Y ^ D * (δ + F.PX X (φ - φ'))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by positivity)
    refine h2.trans ?_
    have h3 : 0 ≤ C₁ * Y ^ D * (δ + F.PX X (φ - φ')) := by positivity
    rw [hD₁]; nlinarith
  have hexp : ∀ ψ, (1 + F.PX X ψ) ^ (2 * D) ≤ C₂ * Real.exp (c₁ * E.qX X ψ) * ∏ x ∈ X, F.G x ψ := by
    intro ψ
    refine (habs X hX ψ).trans ?_
    rw [prod_G_eq, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
    have h1 := mul_le_mul_of_nonneg_right (min_le_left c₁ 1) (qX_nonneg (E := E) X ψ)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right c₁ 1) (QX_nonneg (F := F) X ψ)
    rw [← hη] at h1 h2
    linarith
  have hpow : C₁ * Y ^ d ≤ D₁ * Y ^ D := mul_le_mul (by rw [hD₁]; exact le_add_of_nonneg_right (by positivity))
    (pow_le_pow_right₀ hY1 (by omega)) (by positivity) hD₁0
  have h := master hP hP' hs (by positivity : 0 ≤ δ + F.PX X (φ - φ')) hD₁0 (htri φ φ')
    (by rw [← hsym]; exact htri φ' φ) (hM'.trans hpow)
    (hMM.trans (mul_le_mul_of_nonneg_right hpow (by positivity))) hAA (hlow φ hG) (hlow φ' hG') (hexp φ) (hexp φ')
  exact h

end FSp

end Flow

end ConformalPhi4
