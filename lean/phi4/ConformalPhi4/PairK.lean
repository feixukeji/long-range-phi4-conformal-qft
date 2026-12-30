/-
引理 14.2(b)：`K = Q e^{-V} + R` 与 `P` 的成对的界，权是 `∏ H_x`。
-/
import ConformalPhi4.PairReg
import ConformalPhi4.OneStep

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L} {n : ℕ}

namespace Fld.PS

variable {τ τ' : ℝ} {X : Finset Blk} {c d : 𝔽 × Bool → ℝ} {W W' : 𝔽 → ℝ}

lemma add (h : F.PS n τ X c W) (h' : F.PS n τ X d W') : F.PS n τ X (fun r => c r + d r) fun φ => W φ + W' φ := by
  refine ⟨h.b0.add h'.b0, h.b1.add h'.b1, ?_⟩
  have h1 := h.df.add h'.df
  have e1 : (fun φ => c (φ, true) - c (φ, false) + (d (φ, true) - d (φ, false))) =
      fun φ => c (φ, true) + d (φ, true) - (c (φ, false) + d (φ, false)) := funext fun φ => by ring
  rw [e1] at h1
  exact h1.mono fun φ => le_of_eq (by ring)

lemma mono_tau (hτ : 0 < τ') (hle : τ' ≤ τ) (h : F.PS n τ X c W) : F.PS n τ' X c W :=
  ⟨h.b0, h.b1, h.df.mono fun φ => div_le_div_of_nonneg_left (h.nonneg φ) hτ hle⟩

end Fld.PS

/-! ### 权 -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ζ : Bool → Ω → 𝔽} {S δ η : ℝ}

/-- 多项式因子之积。 -/
noncomputable def Lam (F : Fld 𝔽 L) (ζ : Bool → Ω → 𝔽) (S η : ℝ) (m : ℕ) (X : Finset Blk) (ω : Ω) : ℝ :=
  ∏ x ∈ X, (1 + η * sx F ζ S x ω) ^ m

lemma one_le_Lam (hη : 0 ≤ η) (m : ℕ) (X : Finset Blk) (ω : Ω) : 1 ≤ Lam F ζ S η m X ω := by
  have h : ∏ _x ∈ X, (1 : ℝ) ≤ Lam F ζ S η m X ω := prod_le_prod (fun _ _ => zero_le_one) fun x _ => one_le_pow₀ (by
    have := mul_nonneg hη (sx_nonneg (F := F) (ζ := ζ) (S := S) x ω); linarith)
  rwa [prod_const_one] at h

lemma one_add_sum_le {β : Type*} (s : Finset β) {f : β → ℝ} (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h1 : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i _ => hf i
    have h2 := mul_le_mul_of_nonneg_left ih (by have := hf a; linarith : 0 ≤ 1 + f a)
    nlinarith [mul_nonneg (hf a) h1]

lemma prod_Hw' (m : ℕ) (X : Finset Blk) (ω : Ω) (φ : 𝔽) : ∏ x ∈ X, Hw F ζ S η m x ω φ =
    (∏ x ∈ X, (F.Gh x (ζ false ω) φ + F.Gh x (ζ true ω) φ)) * Lam F ζ S η m X ω := prod_mul_distrib

lemma G_le_Hw (b : Bool) (X : Finset Blk) (ω : Ω) (φ : 𝔽) :
    ∏ x ∈ X, F.G x (ζ b ω + φ) ≤ ∏ x ∈ X, (F.Gh x (ζ false ω) φ + F.Gh x (ζ true ω) φ) := by
  refine prod_le_prod (fun x _ => (F.G_pos x _).le) fun x _ => ?_
  have h1 := F.one_le_Gh x (ζ false ω) φ
  have h2 := F.one_le_Gh x (ζ true ω) φ
  cases b
  · exact (F.G_le_Gh x _ φ).trans (by linarith)
  · exact (F.G_le_Gh x _ φ).trans (by linarith)

lemma prod_le_Hw (hη : 0 ≤ η) (m : ℕ) (X : Finset Blk) (ω : Ω) (φ : 𝔽) :
    ∏ x ∈ X, (F.Gh x (ζ false ω) φ + F.Gh x (ζ true ω) φ) ≤ ∏ x ∈ X, Hw F ζ S η m x ω φ := by
  rw [prod_Hw']
  exact le_mul_of_one_le_right (prod_nonneg fun x _ => by
    have h1 := F.one_le_Gh x (ζ false ω) φ
    have h2 := F.one_le_Gh x (ζ true ω) φ
    linarith) (one_le_Lam hη m X ω)

/-- **两场之差被权吸收。** -/
lemma dif_le (h : CouHyp F 0 P ζ S δ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S) (hη : 0 < η) (hη1 : η ≤ 1) {e m : ℕ}
    (he : e + 1 ≤ m) {X : Finset Blk} (hX : ∀ x ∈ X, x.lev = 0) (ω : Ω) :
    (δ + F.PX X (ζ true ω - ζ false ω)) * (1 + F.PX X (ζ true ω - ζ false ω)) ^ e ≤
      δ * (η⁻¹ ^ m * Lam F ζ S η m X ω) := by
  set s := ∑ x ∈ X, sx F ζ S x ω with hs
  have hs0 : 0 ≤ s := sum_nonneg fun x _ => sx_nonneg x ω
  have hP0 := F.PX_nonneg X (ζ true ω - ζ false ω)
  have h1 : F.PX X (ζ true ω - ζ false ω) ≤ δ * s := by
    rw [hs, mul_sum]; exact sum_le_sum fun x hx => h.sx_le hδ hS (hX x hx) ω
  set p := F.PX X (ζ true ω - ζ false ω) with hp
  have h2 : δ + p ≤ δ * (1 + s) := by linarith
  have h3 : 1 + p ≤ 1 + s := by nlinarith
  have h4 : 1 + s ≤ η⁻¹ * ∏ x ∈ X, (1 + η * sx F ζ S x ω) := by
    have h5 : 1 + η * s ≤ ∏ x ∈ X, (1 + η * sx F ζ S x ω) := by
      rw [hs, mul_sum]
      exact one_add_sum_le X fun x => mul_nonneg hη.le (sx_nonneg x ω)
    rw [le_inv_mul_iff₀ hη]
    nlinarith
  have h1s : 1 ≤ 1 + s := by linarith
  calc (δ + p) * (1 + p) ^ e ≤ δ * (1 + s) * (1 + s) ^ e :=
        mul_le_mul h2 (pow_le_pow_left₀ (by linarith) h3 e) (by positivity) (by positivity)
    _ = δ * (1 + s) ^ (e + 1) := by ring
    _ ≤ δ * (1 + s) ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1s he) hδ
    _ ≤ δ * (η⁻¹ * ∏ x ∈ X, (1 + η * sx F ζ S x ω)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h4 m) hδ
    _ = _ := by rw [mul_pow, Lam, prod_pow]

variable [MeasurableAdd₂ 𝔽]

/-- 差的界加单个的界给出成对的界。 -/
lemma PS_of {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (h : CouHyp F 0 P ζ S δ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S)
    (hη : 0 < η) (hη1 : η ≤ 1) {e m : ℕ} (he : e + 1 ≤ m) {X : Finset Blk} (hX : ∀ x ∈ X, x.lev = 0) (ω : Ω)
    {a : 𝔽 × Bool → ℝ} {Y : 𝔽 → ℝ} (hY : ∀ φ, 0 ≤ Y φ)
    (hYH : ∀ φ, Y φ ≤ 2 * ∏ x ∈ X, (F.Gh x (ζ false ω) φ + F.Gh x (ζ true ω) φ))
    (h1 : ∀ b, F.BW n X (fun φ => a (φ, b)) fun φ => k * ∏ x ∈ X, (F.Gh x (ζ false ω) φ + F.Gh x (ζ true ω) φ))
    (h2 : F.BW n X (fun φ => a (φ, true) - a (φ, false)) fun φ =>
      C * (δ + F.PX X (ζ true ω - ζ false ω)) * (1 + F.PX X (ζ true ω - ζ false ω)) ^ e * Y φ)
    {τ : ℝ} (hτ : 0 < τ) (hτC : 2 * C * η⁻¹ ^ m / k * δ * τ ≤ 1) :
    F.PS n τ X a fun φ => k * ∏ x ∈ X, Hw F ζ S η m x ω φ := by
  have hle := fun φ => mul_le_mul_of_nonneg_left (prod_le_Hw (F := F) (ζ := ζ) (S := S) hη.le m X ω φ) hk.le
  refine ⟨(h1 false).mono hle, (h1 true).mono hle, h2.mono fun φ => ?_⟩
  set Z := ∏ x ∈ X, (F.Gh x (ζ false ω) φ + F.Gh x (ζ true ω) φ) with hZ
  have hZ0 : 0 ≤ Z := prod_nonneg fun x _ => by
    have h1 := F.one_le_Gh x (ζ false ω) φ
    have h2 := F.one_le_Gh x (ζ true ω) φ
    linarith
  have h3 := dif_le h hδ hδ1 hS hη hη1 he hX ω
  have hL := one_le_Lam (F := F) (ζ := ζ) (S := S) hη.le m X ω
  rw [prod_Hw', ← hZ, le_div_iff₀ hτ]
  have h4 : C * (δ + F.PX X (ζ true ω - ζ false ω)) * (1 + F.PX X (ζ true ω - ζ false ω)) ^ e * Y φ ≤
      C * (δ * (η⁻¹ ^ m * Lam F ζ S η m X ω)) * (2 * Z) := by
    rw [mul_assoc C]
    refine mul_le_mul (mul_le_mul_of_nonneg_left h3 hC) (hYH φ) (hY φ) ?_
    have : 0 ≤ Lam F ζ S η m X ω := by linarith
    positivity
  have h5 : 2 * C * η⁻¹ ^ m * δ * τ ≤ k := by
    have := mul_le_mul_of_nonneg_right hτC hk.le
    have e1 : 2 * C * η⁻¹ ^ m / k * δ * τ * k = 2 * C * η⁻¹ ^ m * δ * τ := by field_simp
    rw [e1, one_mul] at this; exact this
  have h6 : 0 ≤ Z * Lam F ζ S η m X ω := mul_nonneg hZ0 (by linarith)
  calc _ ≤ C * (δ * (η⁻¹ ^ m * Lam F ζ S η m X ω)) * (2 * Z) * τ := mul_le_mul_of_nonneg_right h4 hτ.le
    _ = 2 * C * η⁻¹ ^ m * δ * τ * (Z * Lam F ζ S η m X ω) := by ring
    _ ≤ k * (Z * Lam F ζ S η m X ω) := mul_le_mul_of_nonneg_right h5 h6

/-- 单个的界。 -/
lemma single_shift {X : Finset Blk} {a : 𝔽 → ℝ} {k : ℝ} (hk : 0 ≤ k) (h : F.BdN n X a k) (b : Bool) (ω : Ω) :
    F.BW n X (fun φ => a (ζ b ω + φ)) fun φ => k * ∏ x ∈ X, (F.Gh x (ζ false ω) φ + F.Gh x (ζ true ω) φ) :=
  (Fld.BW.shift h (ζ b ω)).mono fun φ => mul_le_mul_of_nonneg_left (G_le_Hw b X ω φ) hk

/-- **`R` 的成对的界。** -/
theorem R_PS [MeasurableSMul₂ ℝ 𝔽] (h : CouHyp F 0 P ζ S δ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S) (hη : 0 < η)
    (hη1 : η ≤ 1) {m : ℕ} (hm : 1 ≤ m) {X : Finset Blk} (hX : ∀ x ∈ X, x.lev = 0) (ω : Ω) {R : 𝔽 → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hR : F.NiceN (n + 1) X R) (hb : F.BdP n X R r) {τ : ℝ} (hτ : 0 < τ)
    (hτC : 2 * η⁻¹ ^ m * δ * τ ≤ 1) :
    F.PS n τ X (fun q => R (ζ q.2 ω + q.1)) fun φ => r * ∏ x ∈ X, Hw F ζ S η m x ω φ := by
  have hd := Fld.R_diff hR hb hr (ζ false ω) (ζ true ω)
  have hY : ∀ φ, 0 ≤ ∏ x ∈ X, F.G x (ζ false ω + φ) + ∏ x ∈ X, F.G x (ζ true ω + φ) := fun φ =>
    add_nonneg (F.prod_G_nonneg X _) (F.prod_G_nonneg X _)
  rcases hr.eq_or_lt with h0 | h0
  · have h1 := fun b => single_shift (F := F) (ζ := ζ) hr hb.bd b ω
    refine ⟨(h1 false).mono fun φ => ?_, (h1 true).mono fun φ => ?_, hd.mono fun φ => ?_⟩ <;>
      simp [← h0]
  · refine PS_of (C := r) (e := 0) h0 hr h hδ hδ1 hS hη hη1 (by omega) hX ω hY (fun φ => ?_)
      (fun b => single_shift hr hb.bd b ω) (hd.mono fun φ => ?_) hτ ?_
    · have h1 := G_le_Hw (F := F) (ζ := ζ) false X ω φ
      have h2 := G_le_Hw (F := F) (ζ := ζ) true X ω φ
      linarith
    · rw [pow_zero, mul_one]
      have := F.PX_nonneg X (ζ true ω - ζ false ω)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hr) (hY φ)
    · have e1 : 2 * r * η⁻¹ ^ m / r = 2 * η⁻¹ ^ m := by field_simp
      rw [e1]; exact hτC

end

end Flow

end ConformalPhi4
