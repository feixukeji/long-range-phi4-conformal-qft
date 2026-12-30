/-
`n` 阶射流的活动度范数，与两组数据的比较（引理 14.2(b) 用）。

* `BW n X a W`：`a` 只依赖 `X` 上的场，沿直线 `n` 次连续可导，射流 `≤ W(φ)`；
* `BdN n X a A`：权取 `A ∏ G`，它是附录 B 的 `‖a(X)‖_{h, G_κ} ≤ A`（`n₀ = n`）；
* `PS n τ X a W`：`𝔽 × Bool` 上的泛函 `a = (a₀, a₁)`，`‖a₀‖, ‖a₁‖ ≤ W`，`‖a₁ - a₀‖ ≤ W / τ`。
-/
import ConformalPhi4.JetN
import ConformalPhi4.Model
import ConformalPhi4.InsPair

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetN Ins

namespace Fld

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} (F : Fld 𝔽 L)

/-- 沿直线的限制。 -/
noncomputable def ln (a : 𝔽 → ℝ) (φ f : 𝔽) (s : ℝ) : ℂ := ((a (φ + s • f) : ℝ) : ℂ)

/-- 泛函只依赖 `X` 上的场，可测，沿直线 `n` 次连续可导。 -/
structure NiceN (n : ℕ) (X : Finset Blk) (a : 𝔽 → ℝ) : Prop where
  loc : ∀ φ ψ, (∀ x ∈ X, F.p x (φ - ψ) = 0) → a φ = a ψ
  meas : Measurable a
  sm : ∀ φ f, ContDiff ℝ n (ln a φ f)

/-- 带权的界。 -/
structure BW (n : ℕ) (X : Finset Blk) (a : 𝔽 → ℝ) (W : 𝔽 → ℝ) : Prop where
  nice : F.NiceN n X a
  bd : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → Jn n (ln a φ f) 0 ≤ W φ

/-- 活动度的 `n` 阶范数的界。 -/
def BdN (n : ℕ) (X : Finset Blk) (a : 𝔽 → ℝ) (A : ℝ) : Prop :=
  F.BW n X a fun φ => A * ∏ x ∈ X, F.G x φ

variable {F} {n : ℕ} {X Y : Finset Blk} {a b : 𝔽 → ℝ} {W W' : 𝔽 → ℝ}

lemma ln_shift (a : 𝔽 → ℝ) (φ f : 𝔽) (t : ℝ) : (fun s => ln a φ f (t + s)) = ln a (φ + t • f) f := by
  funext s; simp only [ln, add_smul, add_assoc]

lemma Jn_ln (n : ℕ) (a : 𝔽 → ℝ) (φ f : 𝔽) (t : ℝ) : Jn n (ln a φ f) t = Jn n (ln a (φ + t • f) f) 0 := by
  rw [← ln_shift, Jn_shift, add_zero]

lemma ln_mul (a b : 𝔽 → ℝ) (φ f : 𝔽) : ln (fun φ => a φ * b φ) φ f = fun s => ln a φ f s * ln b φ f s := by
  funext s; simp only [ln, Complex.ofReal_mul]

lemma ln_add (a b : 𝔽 → ℝ) (φ f : 𝔽) : ln (fun φ => a φ + b φ) φ f = fun s => ln a φ f s + ln b φ f s := by
  funext s; simp only [ln, Complex.ofReal_add]

lemma ln_sub (a b : 𝔽 → ℝ) (φ f : 𝔽) : ln (fun φ => a φ - b φ) φ f = fun s => ln a φ f s - ln b φ f s := by
  funext s; simp only [ln, Complex.ofReal_sub]

lemma ln_smul (c : ℝ) (a : 𝔽 → ℝ) (φ f : 𝔽) : ln (fun φ => c * a φ) φ f = fun s => (c : ℂ) * ln a φ f s := by
  funext s; simp only [ln, Complex.ofReal_mul]

lemma ln_const (c : ℝ) (φ f : 𝔽) : ln (fun _ : 𝔽 => c) φ f = fun _ => (c : ℂ) := rfl

namespace NiceN

lemma mono (h : F.NiceN n X a) (hXY : X ⊆ Y) : F.NiceN n Y a :=
  ⟨fun φ ψ h1 => h.loc φ ψ fun x hx => h1 x (hXY hx), h.meas, h.sm⟩

lemma const (n : ℕ) (X : Finset Blk) (c : ℝ) : F.NiceN n X fun _ => c :=
  ⟨fun _ _ _ => rfl, measurable_const, fun φ f => by rw [ln_const]; exact contDiff_const⟩

lemma add (ha : F.NiceN n X a) (hb : F.NiceN n X b) : F.NiceN n X fun φ => a φ + b φ :=
  ⟨fun φ ψ h => by rw [ha.loc φ ψ h, hb.loc φ ψ h], ha.meas.add hb.meas, fun φ f => by
    rw [ln_add]; exact (ha.sm φ f).add (hb.sm φ f)⟩

lemma mul (ha : F.NiceN n X a) (hb : F.NiceN n X b) : F.NiceN n X fun φ => a φ * b φ :=
  ⟨fun φ ψ h => by rw [ha.loc φ ψ h, hb.loc φ ψ h], ha.meas.mul hb.meas, fun φ f => by
    rw [ln_mul]; exact (ha.sm φ f).mul (hb.sm φ f)⟩

lemma sub (ha : F.NiceN n X a) (hb : F.NiceN n X b) : F.NiceN n X fun φ => a φ - b φ :=
  ⟨fun φ ψ h => by rw [ha.loc φ ψ h, hb.loc φ ψ h], ha.meas.sub hb.meas, fun φ f => by
    rw [ln_sub]; exact (ha.sm φ f).sub (hb.sm φ f)⟩

lemma neg (ha : F.NiceN n X a) : F.NiceN n X fun φ => -a φ := by
  simpa only [zero_sub] using (const n X 0).sub ha

lemma exp (ha : F.NiceN n X a) : F.NiceN n X fun φ => Real.exp (a φ) :=
  ⟨fun φ ψ h => by rw [ha.loc φ ψ h], ha.meas.exp, fun φ f => by
    have h1 : ln (fun φ => Real.exp (a φ)) φ f = fun s => Complex.exp (ln a φ f s) := by
      funext s; simp only [ln, Complex.ofReal_exp]
    rw [h1]; exact (ha.sm φ f).cexp⟩

lemma sum {β : Type*} (s : Finset β) {a : β → 𝔽 → ℝ} (h : ∀ i ∈ s, F.NiceN n X (a i)) :
    F.NiceN n X fun φ => ∑ i ∈ s, a i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const n X 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma prod {β : Type*} (s : Finset β) {a : β → 𝔽 → ℝ} (h : ∀ i ∈ s, F.NiceN n X (a i)) :
    F.NiceN n X fun φ => ∏ i ∈ s, a i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const n X 1
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end NiceN

open Classical in
section

namespace BW

lemma nonneg (h : F.BW n X a W) (φ : 𝔽) : 0 ≤ W φ :=
  (Jn_nonneg _ _ _).trans (h.bd φ 0 fun x _ => by rw [map_zero]; exact zero_le_one)

lemma val (h : F.BW n X a W) (φ : 𝔽) : |a φ| ≤ W φ := by
  have h1 := (norm_le_Jn _ _ _).trans (h.bd φ 0 fun x _ => by rw [map_zero]; exact zero_le_one)
  simpa [ln] using h1

lemma line (h : F.BW n X a W) {f : 𝔽} (hf : ∀ x ∈ X, F.p x f ≤ 1) (φ : 𝔽) (t : ℝ) :
    Jn n (ln a φ f) t ≤ W (φ + t • f) := by
  rw [Jn_ln]; exact h.bd _ f hf

lemma mono (h : F.BW n X a W) (hW : ∀ φ, W φ ≤ W' φ) : F.BW n X a W' :=
  ⟨h.nice, fun φ f hf => (h.bd φ f hf).trans (hW φ)⟩

lemma mono_set (h : F.BW n X a W) (hXY : X ⊆ Y) : F.BW n Y a W :=
  ⟨h.nice.mono hXY, fun φ f hf => h.bd φ f fun x hx => hf x (hXY hx)⟩

lemma zero (n : ℕ) (X : Finset Blk) (hW : ∀ φ, 0 ≤ W φ) : F.BW n X (fun _ => 0) W :=
  ⟨NiceN.const n X 0, fun φ f _ => by rw [ln_const]; simpa using hW φ⟩

lemma const (n : ℕ) (X : Finset Blk) (c : ℝ) : F.BW n X (fun _ => c) fun _ => |c| :=
  ⟨NiceN.const n X c, fun φ f _ => by rw [ln_const]; simp⟩

lemma add (ha : F.BW n X a W) (hb : F.BW n X b W') :
    F.BW n X (fun φ => a φ + b φ) fun φ => W φ + W' φ :=
  ⟨ha.nice.add hb.nice, fun φ f hf => by
    rw [ln_add]
    exact (Jn_add_le (ha.nice.sm φ f) (hb.nice.sm φ f) 0).trans (add_le_add (ha.bd φ f hf) (hb.bd φ f hf))⟩

lemma sub (ha : F.BW n X a W) (hb : F.BW n X b W') :
    F.BW n X (fun φ => a φ - b φ) fun φ => W φ + W' φ :=
  ⟨ha.nice.sub hb.nice, fun φ f hf => by
    rw [ln_sub]
    exact (Jn_sub_le (ha.nice.sm φ f) (hb.nice.sm φ f) 0).trans (add_le_add (ha.bd φ f hf) (hb.bd φ f hf))⟩

lemma smul (c : ℝ) (ha : F.BW n X a W) : F.BW n X (fun φ => c * a φ) fun φ => |c| * W φ :=
  ⟨(NiceN.const n X c).mul ha.nice, fun φ f hf => by
    rw [ln_smul, Jn_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ha.bd φ f hf) (abs_nonneg c)⟩

lemma mul (ha : F.BW n X a W) (hb : F.BW n Y b W') :
    F.BW n (X ∪ Y) (fun φ => a φ * b φ) fun φ => W φ * W' φ :=
  ⟨(ha.nice.mono subset_union_left).mul (hb.nice.mono subset_union_right), fun φ f hf => by
    rw [ln_mul]
    exact (Jn_mul_le (ha.nice.sm φ f) (hb.nice.sm φ f) 0).trans
      (mul_le_mul (ha.bd φ f fun x hx => hf x (mem_union_left _ hx))
        (hb.bd φ f fun x hx => hf x (mem_union_right _ hx)) (Jn_nonneg _ _ _) (ha.nonneg φ))⟩

lemma mul' (ha : F.BW n X a W) (hb : F.BW n X b W') :
    F.BW n X (fun φ => a φ * b φ) fun φ => W φ * W' φ := by
  have := ha.mul hb
  rwa [union_self] at this

/-- 平移。 -/
lemma shift [MeasurableAdd 𝔽] (h : F.BW n X a W) (ζ : 𝔽) :
    F.BW n X (fun φ => a (ζ + φ)) fun φ => W (ζ + φ) := by
  have h1 : ∀ φ f, ln (fun φ => a (ζ + φ)) φ f = ln a (ζ + φ) f := fun φ f => by
    funext s; simp only [ln, add_assoc]
  refine ⟨⟨fun φ ψ h2 => h.nice.loc _ _ fun x hx => by rw [add_sub_add_left_eq_sub]; exact h2 x hx,
    h.nice.meas.comp (measurable_const_add ζ), fun φ f => by rw [h1]; exact h.nice.sm _ f⟩,
    fun φ f hf => by rw [h1]; exact h.bd _ f hf⟩

lemma sum {β : Type*} (s : Finset β) {a : β → 𝔽 → ℝ} {W : β → 𝔽 → ℝ}
    (h : ∀ i ∈ s, F.BW n X (a i) (W i)) :
    F.BW n X (fun φ => ∑ i ∈ s, a i φ) fun φ => ∑ i ∈ s, W i φ := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (F := F) (W := fun _ => 0) n X fun _ => le_rfl
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end BW

/-- 范数的抽象性质。 -/
theorem normSysN (F : Fld 𝔽 L) (n : ℕ) : NormSys (F.BdN n) where
  zero := fun X => BW.zero n X fun φ => by simp
  one := (BW.const n ∅ 1).mono fun φ => by simp
  add := fun {X a b A B} ha hb => (BW.add ha hb).mono fun φ => (add_mul _ _ _).ge
  smul := fun {X a A} c ha => (BW.smul c ha).mono fun φ => (mul_assoc _ _ _).ge
  mono := fun {X a A B} ha hAB => BW.mono ha fun φ =>
    mul_le_mul_of_nonneg_right hAB (F.prod_G_nonneg X φ)
  mul := fun {X Y a b A B} hXY ha hb => (BW.mul ha hb).mono fun φ => by
    show _ ≤ A * B * ∏ x ∈ X ∪ Y, F.G x φ
    rw [prod_union hXY]; exact le_of_eq (by ring)

/-! ### 两组数据的比较 -/

/-- 成对的带权的界。 -/
structure PS (F : Fld 𝔽 L) (n : ℕ) (τ : ℝ) (X : Finset Blk) (a : 𝔽 × Bool → ℝ) (W : 𝔽 → ℝ) : Prop where
  b0 : F.BW n X (fun φ => a (φ, false)) W
  b1 : F.BW n X (fun φ => a (φ, true)) W
  df : F.BW n X (fun φ => a (φ, true) - a (φ, false)) fun φ => W φ / τ

variable {τ : ℝ} {c d : 𝔽 × Bool → ℝ}

namespace PS

lemma nonneg (h : F.PS n τ X c W) (φ : 𝔽) : 0 ≤ W φ := h.b0.nonneg φ

lemma mono (hτ : 0 < τ) (h : F.PS n τ X c W) (hW : ∀ φ, W φ ≤ W' φ) : F.PS n τ X c W' :=
  ⟨h.b0.mono hW, h.b1.mono hW, h.df.mono fun φ => div_le_div_of_nonneg_right (hW φ) hτ.le⟩

lemma mono_set (h : F.PS n τ X c W) (hXY : X ⊆ Y) : F.PS n τ Y c W :=
  ⟨h.b0.mono_set hXY, h.b1.mono_set hXY, h.df.mono_set hXY⟩

lemma mul (hτ : 0 < τ) (hc : F.PS n τ X c W) (hd : F.PS n τ Y d W') :
    F.PS n τ (X ∪ Y) (fun r => c r * d r) fun φ => 2 * W φ * W' φ := by
  have h0 : ∀ φ, 0 ≤ W φ * W' φ := fun φ => mul_nonneg (hc.nonneg φ) (hd.nonneg φ)
  refine ⟨(hc.b0.mul hd.b0).mono fun φ => by nlinarith [h0 φ],
    (hc.b1.mul hd.b1).mono fun φ => by nlinarith [h0 φ], ?_⟩
  have h1 := (hc.df.mul hd.b1).add (hc.b0.mul hd.df)
  have h2 : (fun φ => (c (φ, true) - c (φ, false)) * d (φ, true) +
      c (φ, false) * (d (φ, true) - d (φ, false))) =
      fun φ => c (φ, true) * d (φ, true) - c (φ, false) * d (φ, false) := by funext φ; ring
  rw [h2] at h1
  exact h1.mono fun φ => le_of_eq (by field_simp; ring)

lemma one (hτ : 0 < τ) (n : ℕ) (X : Finset Blk) : F.PS n τ X (fun _ => 1) fun _ => 1 :=
  ⟨(BW.const n X 1).mono fun _ => by simp, (BW.const n X 1).mono fun _ => by simp, by
    simp only [sub_self]; exact BW.zero n X fun _ => by positivity⟩

lemma prod {β : Type*} (hτ : 0 < τ) (s : Finset β) {S : β → Finset Blk}
    {c : β → 𝔽 × Bool → ℝ} {W : β → 𝔽 → ℝ} (h : ∀ i ∈ s, F.PS n τ (S i) (c i) (W i)) :
    F.PS n τ (s.biUnion S) (fun r => ∏ i ∈ s, c i r) fun φ => ∏ i ∈ s, (2 * W i φ) := by
  induction s using Finset.induction_on with
  | empty => simpa using one (F := F) hτ n ∅
  | insert i s hi ih =>
    simp only [prod_insert hi, biUnion_insert]
    exact ((h i (mem_insert_self _ _)).mul hτ (ih fun j hj => h j (mem_insert_of_mem hj)))

/-- 两位相同的数据。 -/
lemma same (hτ : 0 < τ) {a : 𝔽 → ℝ} (h : F.BW n X a W) : F.PS n τ X (fun r => a r.1) W :=
  ⟨h, h, by simp only [sub_self]; exact BW.zero n X fun φ => div_nonneg (h.nonneg φ) hτ.le⟩

/-- 化为成对的范数系。 -/
lemma pairBd (hτ : 0 < τ) {A : ℝ} (hA : 0 ≤ A) (h : F.PS n τ X c fun φ => A * ∏ x ∈ X, F.G x φ) :
    PairBd (F.BdN n) τ X c (2 * A) := by
  refine ⟨A, A / τ, hA, by positivity, le_of_eq (by field_simp; ring), h.b0, h.b1, ?_⟩
  exact h.df.mono fun φ => le_of_eq (by ring)

end PS

/-! ### 直线上的成对射流 -/

/-- 两个（复值）函数在 `0` 处的射流及其差。 -/
structure PJ (n : ℕ) (τ : ℝ) (g0 g1 : ℝ → ℂ) (W : ℝ) : Prop where
  s0 : ContDiff ℝ n g0
  s1 : ContDiff ℝ n g1
  b0 : Jn n g0 0 ≤ W
  b1 : Jn n g1 0 ≤ W
  df : Jn n (fun s => g1 s - g0 s) 0 ≤ W / τ

namespace PJ

variable {g0 g1 h0 h1 : ℝ → ℂ} {A B : ℝ}

lemma nonneg (h : PJ n τ g0 g1 A) : 0 ≤ A := (Jn_nonneg _ _ _).trans h.b0

lemma mono (hτ : 0 < τ) (h : PJ n τ g0 g1 A) (hAB : A ≤ B) : PJ n τ g0 g1 B :=
  ⟨h.s0, h.s1, h.b0.trans hAB, h.b1.trans hAB, h.df.trans (div_le_div_of_nonneg_right hAB hτ.le)⟩

lemma mul (hτ : 0 < τ) (hg : PJ n τ g0 g1 A) (hh : PJ n τ h0 h1 B) :
    PJ n τ (fun s => g0 s * h0 s) (fun s => g1 s * h1 s) (2 * A * B) := by
  have hA := hg.nonneg
  have hB := hh.nonneg
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  refine ⟨hg.s0.mul hh.s0, hg.s1.mul hh.s1, ?_, ?_, ?_⟩
  · refine (Jn_mul_le hg.s0 hh.s0 0).trans ((mul_le_mul hg.b0 hh.b0 (Jn_nonneg _ _ _) hA).trans ?_)
    nlinarith
  · refine (Jn_mul_le hg.s1 hh.s1 0).trans ((mul_le_mul hg.b1 hh.b1 (Jn_nonneg _ _ _) hA).trans ?_)
    nlinarith
  · have e : (fun s => g1 s * h1 s - g0 s * h0 s) =
        fun s => (g1 s - g0 s) * h1 s + g0 s * (h1 s - h0 s) := by funext s; ring
    rw [e]
    refine (Jn_add_le ((hg.s1.sub hg.s0).mul hh.s1) (hg.s0.mul (hh.s1.sub hh.s0)) 0).trans ?_
    refine (add_le_add ((Jn_mul_le (hg.s1.sub hg.s0) hh.s1 0).trans
      (mul_le_mul hg.df hh.b1 (Jn_nonneg _ _ _) (div_nonneg hA hτ.le)))
      ((Jn_mul_le hg.s0 (hh.s1.sub hh.s0) 0).trans
      (mul_le_mul hg.b0 hh.df (Jn_nonneg _ _ _) hA))).trans (le_of_eq ?_)
    field_simp; ring

lemma prod {β : Type*} (hτ : 0 < τ) (s : Finset β) {g0 g1 : β → ℝ → ℂ} {A : β → ℝ}
    (h : ∀ i ∈ s, PJ n τ (g0 i) (g1 i) (A i)) :
    PJ n τ (fun r => ∏ i ∈ s, g0 i r) (fun r => ∏ i ∈ s, g1 i r) (∏ i ∈ s, (2 * A i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    refine ⟨contDiff_const, contDiff_const, by simp, by simp, ?_⟩
    simp only [sub_self]; simp [hτ.le]
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul hτ (ih fun j hj => h j (mem_insert_of_mem hj))

end PJ

/-- 由直线上的界得到成对的界。 -/
lemma PS.of_line {c : 𝔽 × Bool → ℝ} (h0 : F.NiceN n X fun φ => c (φ, false))
    (h1 : F.NiceN n X fun φ => c (φ, true))
    (h : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → PJ n τ (ln (fun φ => c (φ, false)) φ f)
      (ln (fun φ => c (φ, true)) φ f) (W φ)) : F.PS n τ X c W :=
  ⟨⟨h0, fun φ f hf => (h φ f hf).b0⟩, ⟨h1, fun φ f hf => (h φ f hf).b1⟩,
    ⟨h1.sub h0, fun φ f hf => by rw [ln_sub]; exact (h φ f hf).df⟩⟩

lemma PS.line {c : 𝔽 × Bool → ℝ} (h : F.PS n τ X c W) {φ f : 𝔽} (hf : ∀ x ∈ X, F.p x f ≤ 1) :
    PJ n τ (ln (fun φ => c (φ, false)) φ f) (ln (fun φ => c (φ, true)) φ f) (W φ) :=
  ⟨h.b0.nice.sm φ f, h.b1.nice.sm φ f, h.b0.bd φ f hf, h.b1.bd φ f hf, by
    have := h.df.bd φ f hf; rwa [ln_sub] at this⟩

/-! ### 换成较大的块 -/

lemma NiceN.up {Z : Finset Blk} (h : F.NiceN n X a) (hZ : ∀ x ∈ X, ConformalPhi4.Tiling.up (L := L) x ∈ Z) :
    F.NiceN n Z a :=
  ⟨fun φ ψ h1 => h.loc φ ψ fun x hx => le_antisymm ((F.p_up x _).trans (h1 _ (hZ x hx)).le)
    (apply_nonneg _ _), h.meas, h.sm⟩

lemma BW.up {Z : Finset Blk} (h : F.BW n X a W) (hZ : ∀ x ∈ X, ConformalPhi4.Tiling.up (L := L) x ∈ Z) :
    F.BW n Z a W :=
  ⟨h.nice.up hZ, fun φ f hf => h.bd φ f fun x hx => (F.p_up x f).trans (hf _ (hZ x hx))⟩

lemma PS.up {Z : Finset Blk} {c : 𝔽 × Bool → ℝ} (h : F.PS n τ X c W)
    (hZ : ∀ x ∈ X, ConformalPhi4.Tiling.up (L := L) x ∈ Z) : F.PS n τ Z c W :=
  ⟨h.b0.up hZ, h.b1.up hZ, h.df.up hZ⟩

/-! ### 对涨落场积分 -/

lemma exists_scale (X : Finset Blk) (f : 𝔽) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ X, F.p x (c • f) ≤ 1 := by
  have h0 : 0 ≤ ∑ x ∈ X, F.p x f := sum_nonneg fun x _ => apply_nonneg _ _
  refine ⟨(1 + ∑ x ∈ X, F.p x f)⁻¹, by positivity, fun x hx => ?_⟩
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
  have := single_le_sum (f := fun x => F.p x f) (fun x _ => apply_nonneg _ _) hx
  linarith

theorem BW.integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {a : Ω → 𝔽 → ℝ}
    {W : Ω → 𝔽 → ℝ} (h : ∀ ω, F.BW n X (a ω) (W ω)) (hm : Measurable fun r : 𝔽 × Ω => a r.2 r.1)
    (hW : ∀ φ, Integrable (fun ω => W ω φ) P) (hc : ∀ ω, ConvexOn ℝ Set.univ (W ω)) :
    F.BW n X (fun φ => ∫ ω, a ω φ ∂P) fun φ => ∫ ω, W ω φ ∂P := by
  have hmω : ∀ φ, Measurable fun ω => ((a ω φ : ℝ) : ℂ) := fun φ =>
    (hm.comp (measurable_const.prodMk measurable_id)).complex_ofReal
  have hcast : ∀ φ f, ln (fun φ => ∫ ω, a ω φ ∂P) φ f = fun s => ∫ ω, ln (a ω) φ f s ∂P := fun φ f =>
    funext fun s => integral_ofReal.symm
  have hdom : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → ∀ t₀ : ℝ, ∃ b : Ω → ℝ, Integrable b P ∧
      ∀ ω, ∀ t ∈ Metric.ball t₀ 1, Jn n (ln (a ω) φ f) t ≤ b ω := by
    intro φ f hf t₀
    refine ⟨fun ω => W ω (φ + (t₀ - 1) • f) + W ω (φ + (t₀ + 1) • f), (hW _).add (hW _),
      fun ω t ht => ((h ω).line hf φ t).trans ?_⟩
    have ht' : |t - t₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at ht
    obtain ⟨h1, h2⟩ := abs_lt.1 ht'
    have h3 := cvx_line (hc ω) φ f ht'
    have h4 := (h ω).nonneg (φ + (t₀ - 1) • f)
    have h5 := (h ω).nonneg (φ + (t₀ + 1) • f)
    nlinarith
  refine ⟨⟨fun φ ψ hφ => ?_, ?_, fun φ f => ?_⟩, fun φ f hf => ?_⟩
  · exact integral_congr_ae (Eventually.of_forall fun ω => (h ω).nice.loc φ ψ hφ)
  · exact (hm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  · obtain ⟨c, hc0, hcf⟩ := exists_scale (F := F) X f
    have h1 : ln (fun φ => ∫ ω, a ω φ ∂P) φ f =
        fun s => ln (fun φ => ∫ ω, a ω φ ∂P) φ (c • f) (c⁻¹ * s) := by
      funext s; simp only [ln, smul_smul]
      rw [mul_comm c⁻¹ s, mul_assoc, inv_mul_cancel₀ hc0.ne', mul_one]
    rw [h1, hcast]
    exact (iter_integral (fun s => hmω _) (fun ω => (h ω).nice.sm φ (c • f)) (hdom φ _ hcf)).1.comp
      (contDiff_const.mul contDiff_id)
  · rw [hcast]
    exact Jn_integral_le (fun s => hmω _) (fun ω => (h ω).nice.sm φ f) (hdom φ f hf) 0 (hW φ)
      fun ω => (h ω).bd φ f hf

theorem PS.integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {a : Ω → 𝔽 × Bool → ℝ}
    {W : Ω → 𝔽 → ℝ} (h : ∀ ω, F.PS n τ X (a ω) (W ω))
    (hm : ∀ b, Measurable fun r : 𝔽 × Ω => a r.2 (r.1, b))
    (hW : ∀ φ, Integrable (fun ω => W ω φ) P) (hc : ∀ ω, ConvexOn ℝ Set.univ (W ω)) (hτ : 0 < τ) :
    F.PS n τ X (fun r => ∫ ω, a ω r ∂P) fun φ => ∫ ω, W ω φ ∂P := by
  have h0 := BW.integral (fun ω => (h ω).b0) (hm false) hW hc
  have h1 := BW.integral (fun ω => (h ω).b1) (hm true) hW hc
  refine ⟨h0, h1, ?_⟩
  have hi : ∀ b φ, Integrable (fun ω => a ω (φ, b)) P := fun b φ => by
    refine (hW φ).mono' ((hm b).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    cases b
    · exact (h ω).b0.val φ
    · exact (h ω).b1.val φ
  have h2 := BW.integral (fun ω => (h ω).df) ((hm true).sub (hm false)) (fun φ => (hW φ).div_const τ)
    fun ω => by
      have := (hc ω).smul (inv_nonneg.2 hτ.le)
      simpa only [smul_eq_mul, div_eq_inv_mul] using this
  have h4 : (fun φ => ∫ ω, W ω φ / τ ∂P) = fun φ => (∫ ω, W ω φ ∂P) / τ := funext fun φ =>
    integral_div _ _
  have h2 := h2.mono (W' := fun φ => (∫ ω, W ω φ ∂P) / τ) fun φ => (congrFun h4 φ).le
  have h3 : (fun φ => ∫ ω, a ω (φ, true) - a ω (φ, false) ∂P) =
      fun φ => ∫ ω, a ω (φ, true) ∂P - ∫ ω, a ω (φ, false) ∂P := funext fun φ =>
    integral_sub (hi true φ) (hi false φ)
  rwa [h3] at h2

end

end Fld

end Flow

end ConformalPhi4
