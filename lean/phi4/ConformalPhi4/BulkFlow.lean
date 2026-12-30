/-
无穷体积的流（[2] 的一步映射的数据）与附录 B 的估计，作为命题 15.5 的前提。

`Bulk` 的字段是定义：势 `V`、`Ṽ`，抽取函数 `F = F₀ + F₁`，耦合的递推 `V' = Ṽ_L - V_{F₁}`，活动度 `K_k`。
`Bulk.Est` 是附录 B 的估计：B1、B3、B4、B11 的前提（对 B12 的 `F` 成立）、`V_{F₀}` 的界，以及
`|X| ≤ 8` 时 `‖K_k(X)‖ ≤ κ₀`（B5、B12、B13）。
-/
import ConformalPhi4.StepEst

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster
open Jet (lin par)

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ}

/-- 含 `l` 的小集。 -/
noncomputable def sm (L : ℕ) (l : Blk) : Finset (Finset Blk) := (SmA L (nb {l})).filter fun W => l ∈ W

/-- 涨落场中 `K(X, ζ + φ)`。 -/
noncomputable def KS {F : Fld 𝔽 L} {i : ℕ} (N : Noise F i) (S : Finset N.C) (K : Finset Blk → 𝔽 → ℝ)
    (φ : 𝔽) (X : Finset Blk) : N.Ω → ℝ := fun ω => K X (N.fs S ω + φ)

/-- 涨落场中的 `P`，只在 `Um` 上。 -/
noncomputable def PS {F : Fld 𝔽 L} {i : ℕ} (N : Noise F i) (S : Finset N.C) (Um : Finset Blk)
    (V Vt : Blk → 𝔽 → ℝ) (φ : 𝔽) (x : Blk) : N.Ω → ℝ :=
  fun ω => if x ∈ Um then Pfun V Vt (N.fs S ω) x φ else 0

/-- 本步的块权：`Um` 上是 `e^{-Ṽ}`，其余的块上是 `e^{-V}`。 -/
noncomputable def vS (Um : Finset Blk) (Vt Vo : Blk → 𝔽 → ℝ) (φ : 𝔽) (x : Blk) : ℝ :=
  if x ∈ Um then Real.exp (-Vt x φ) else Real.exp (-Vo x φ)

/-- 对涨落场积分。 -/
noncomputable def 𝔼 {F : Fld 𝔽 L} {i : ℕ} (N : Noise F i) (a : N.Ω → ℝ) : ℝ := ∫ ω, a ω ∂N.P

/-- 无穷体积的流的数据。 -/
structure Bulk (F : Fld 𝔽 L) where
  /-- 第 `i` 层的涨落场 -/
  N : ∀ i, Noise F i
  /-- `V_i(x)`，`i` 是 `x` 的层 -/
  V : Blk → 𝔽 → ℝ
  /-- `Ṽ_i(x)` -/
  Vt : Blk → 𝔽 → ℝ
  F0 : Finset Blk → Blk → ℝ
  F1 : Finset Blk → Blk → 𝔽 → ℝ
  /-- `K_i(X)`，`i` 是 `X` 的层 -/
  K : Finset Blk → 𝔽 → ℝ
  nice_V : ∀ x, F.Nice {x} (V x)
  nice_Vt : ∀ x, F.Nice {x} (Vt x)
  nice_F1 : ∀ W l, F.Nice {l} (F1 W l)
  /-- `V_{i+1} = (Ṽ_i)_L - V_{F₁}` -/
  flow : ∀ l : Blk, 1 ≤ l.lev → ∀ φ, V l φ = ∑ x ∈ kids L {l}, Vt x φ - ∑ W ∈ sm L l, F1 W l φ

namespace Bulk

variable {F : Fld 𝔽 L} (B : Bulk F)

/-- 抽取函数 `F = F₀ + F₁`。 -/
noncomputable def Fn (W : Finset Blk) (l : Blk) (φ : 𝔽) : ℝ := B.F0 W l + B.F1 W l φ

/-- 真空能。 -/
noncomputable def E0 (l : Blk) : ℝ := ∑ W ∈ sm L l, B.F0 W l

/-- `e^{F(W, l)}`。 -/
noncomputable def fp (φ : 𝔽) (W : Finset Blk) (l : Blk) : ℝ := Real.exp (B.Fn W l φ)

/-- `e^{-F(W, l)}`。 -/
noncomputable def fm (φ : 𝔽) (W : Finset Blk) (l : Blk) : ℝ := Real.exp (-B.Fn W l φ)

/-- 新的块权：`N` 中是 `e^{-V}`，其余是 `e^{-Vo}`。 -/
noncomputable def vn (Nw : Finset Blk) (Vo : Blk → 𝔽 → ℝ) (φ : 𝔽) (l : Blk) : ℝ :=
  if l ∈ Nw then Real.exp (-B.V l φ) else Real.exp (-Vo l φ)

/-- 真空能因子。 -/
noncomputable def cst (Nw : Finset Blk) (l : Blk) : ℝ := if l ∈ Nw then Real.exp (B.E0 l) else 1

/-- 体的一步：区域 `Λ' = A` 中由第 `i` 层的活动度 `K` 算出的 `ℰ(S(K), F₀, F₁)(Z)`（附录 B 的 B9、B10、B12）。 -/
noncomputable def next (i : ℕ) (A : Finset Blk) (K : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  (∏ l ∈ Z, Real.exp (B.E0 l))⁻¹ *
    K₂ (Tch L) (up (L := L)) (kids L A) (SmA L A) (𝔼 (B.N i)) (vS (kids L A) B.Vt B.V φ)
      (KS (B.N i) ((kids L A).biUnion (B.N i).nr) K φ)
      (PS (B.N i) ((kids L A).biUnion (B.N i).nr) (kids L A) B.V B.Vt φ) (B.fp φ) (B.fm φ) Z

/-- `K` 是无穷体积的活动度：`K_0 = 0`，`K_{i+1} = ℰ(S(K_i), F₀, F₁)`。 -/
structure IsFlow : Prop where
  zero : ∀ X, ¬ (∃ i, 1 ≤ i ∧ IsPoly L i X) → B.K X = 0
  succ : ∀ i Z, IsPoly L (i + 1) Z → B.K Z = B.next i (nb Z) B.K Z

/-- 附录 B 的估计。 -/
structure Est (κ₀ cP R : ℝ) : Prop where
  B1 : ∀ i, (B.N i).RegBound fun X φ => 2 ^ X.card * ∏ l ∈ X.image (up (L := L)), F.G l φ
  B3 : ∀ x φ f, F.p x f ≤ 1 → J (fun s : ℝ => ((Real.exp (-B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 ≤ 2
  B4 : ∀ x ζ φ f, F.p x f ≤ 1 →
    J (fun s : ℝ => ((Pfun B.V B.Vt ζ x (φ + s • f) : ℝ) : ℂ)) 0 ≤ cP * F.Gh x ζ φ
  B11 : ∀ l : Blk, 1 ≤ l.lev → ∀ z : Finset Blk → ℂ, (∀ W ∈ sm L l, ‖z W‖ ≤ R) → ∀ φ f, F.p l f ≤ 1 →
    J (fun s : ℝ => Complex.exp (((-∑ x ∈ kids L {l}, B.Vt x (φ + s • f) : ℝ) : ℂ) +
      ∑ W ∈ sm L l, z W * ((B.Fn W l (φ + s • f) : ℝ) : ℂ))) 0 ≤ 4 * F.G l φ
  B12 : ∀ l, |B.E0 l| ≤ Real.log 2
  K_small : ∀ i X, IsPoly L i X → X.card ≤ 8 → F.Bd X (B.K X) κ₀

variable {B}

/-! ### 抽取因子 -/

/-- 本步的抽取数据的几何。 -/
structure XD (Λ Um : Finset Blk) (q : Blk → Blk) : Prop where
  um_sub : Um ⊆ Λ
  hq : ∀ x ∈ Um, q x = up (L := L) x
  q_off : ∀ x ∈ Λ, x ∉ Um → q x = x
  sep : ∀ x ∈ Λ, x ∉ Um → x ∉ Um.image q
  fibre : ∀ l ∈ Um.image q, (Λ.filter fun x => q x = l) = kids L {l}
  lev : ∃ i, ∀ l ∈ Um.image q, l.lev = i + 1
  hL : 0 < L

variable {Λ Um : Finset Blk} {q : Blk → Blk} {κ₀ cP R : ℝ} {Vo : Blk → 𝔽 → ℝ}

lemma XD.vL_eq (h : XD (L := L) Λ Um q) {l : Blk} (hl : l ∈ Um.image q) (φ : 𝔽) :
    vL q Λ (vS Um B.Vt Vo φ) l = Real.exp (-∑ x ∈ kids L {l}, B.Vt x φ) := by
  rw [vL, wt, ← sum_neg_distrib, Real.exp_sum, h.fibre l hl]
  refine prod_congr rfl fun x hx => ?_
  rw [← h.fibre l hl] at hx
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  have h3 : x ∈ Um := by
    by_contra h4
    exact h.sep x h1 h4 (by rw [h.q_off x h1 h4] at h2; rw [h2]; exact hl)
  rw [vS, if_pos h3]

lemma XD.sm_of (h : XD (L := L) Λ Um q) {W : Finset Blk} (hW : W ∈ SmA L (Um.image q)) {l : Blk}
    (hl : l ∈ W) : W ∈ sm L l := by
  obtain ⟨h1, h2, h3⟩ := mem_SmA.1 hW
  obtain ⟨i, hi⟩ := h.lev
  exact mem_filter.2 ⟨mem_SmA.2 ⟨small_nb h.hL (fun y hy => hi y (h1 hy)) h2 h3 hl
    (mem_singleton_self l), h2, h3⟩, hl⟩

/-- 指数的下标：`(W, l)`，`l ∈ A`，`W ∋ l` 是小集。 -/
noncomputable def idx (L : ℕ) (A : Finset Blk) : Finset ((_ : Blk) × Finset Blk) := A.sigma (sm L)

lemma lin_idx (A : Finset Blk) (φ f : 𝔽) (y : ((_ : Blk) × Finset Blk) → ℂ) (s : ℝ) :
    lin (idx L A) (fun s : ℝ => ((-∑ l ∈ A, ∑ x ∈ kids L {l}, B.Vt x (φ + s • f) : ℝ) : ℂ))
      (fun k s => ((B.Fn k.2 k.1 (φ + s • f) : ℝ) : ℂ)) y s =
    ∑ l ∈ A, (((-∑ x ∈ kids L {l}, B.Vt x (φ + s • f) : ℝ) : ℂ) +
      ∑ W ∈ sm L l, y ⟨l, W⟩ * ((B.Fn W l (φ + s • f) : ℝ) : ℂ)) := by
  rw [lin, idx, sum_sigma, sum_add_distrib]
  congr 1
  push_cast
  rw [sum_neg_distrib]

lemma nice_Fn (W : Finset Blk) (l : Blk) : F.Nice {l} (B.Fn W l) :=
  (nice_const _ (B.F0 W l)).add (B.nice_F1 W l)

/-- **抽取因子的范数。** -/
theorem alt_bound (hE : B.Est κ₀ cP R) {R' : ℝ} (hR' : 1 < R') {A : Finset Blk}
    (hA : ∀ l ∈ A, 1 ≤ l.lev) {α : Type*} [DecidableEq α] (𝒜 : Finset α)
    (b : ((_ : Blk) × Finset Blk) → ℂ) (e : α → ((_ : Blk) × Finset Blk) → ℂ)
    (hy : ∀ z : α → ℂ, (∀ a, ‖z a‖ ≤ R') → ∀ k ∈ idx L A, ‖Jet.par 𝒜 b e z k‖ ≤ R) (φ f : 𝔽)
    (hf : ∀ l ∈ A, F.p l f ≤ 1) :
    J (fun s : ℝ => Complex.exp (∑ l ∈ A, (((-∑ x ∈ kids L {l}, B.Vt x (φ + s • f) : ℝ) : ℂ) +
        ∑ W ∈ sm L l, b ⟨l, W⟩ * ((B.Fn W l (φ + s • f) : ℝ) : ℂ))) *
      ∏ a ∈ 𝒜, (Complex.exp (∑ l ∈ A, ∑ W ∈ sm L l,
        e a ⟨l, W⟩ * ((B.Fn W l (φ + s • f) : ℝ) : ℂ)) - 1)) 0 ≤
      7 * (4 ^ A.card * ∏ l ∈ A, F.G l φ) * (2 / R') ^ 𝒜.card := by
  have h0 : ∀ t, D2at (fun s : ℝ => ((-∑ l ∈ A, ∑ x ∈ kids L {l}, B.Vt x (φ + s • f) : ℝ) : ℂ)) t := fun t => by
    have h1 : F.Nice (A.biUnion fun l => kids L {l})
        fun φ => -∑ l ∈ A, ∑ x ∈ kids L {l}, B.Vt x φ :=
      (Nice.sum _ fun l hl => Nice.sum _ fun x hx => (B.nice_Vt x).mono
        (singleton_subset_iff.2 (mem_biUnion.2 ⟨l, hl, hx⟩))).neg
    exact h1.d2 φ f t
  have h1 : ∀ k ∈ idx L A, ∀ t, D2at (fun s : ℝ => ((B.Fn k.2 k.1 (φ + s • f) : ℝ) : ℂ)) t :=
    fun k _ t => (nice_Fn k.2 k.1).d2 φ f t
  have h2 := J_alt_exp (t := 0) h0 h1 𝒜 b e hR' (B := 4 ^ A.card * ∏ l ∈ A, F.G l φ) (R := R) (fun y hy => ?_) hy
  · simp only [lin_idx] at h2
    have h3 : ∀ (a : α) (r : ℝ), ∑ k ∈ idx L A, e a k * ((B.Fn k.2 k.1 (φ + r • f) : ℝ) : ℂ) =
        ∑ l ∈ A, ∑ W ∈ sm L l, e a ⟨l, W⟩ * ((B.Fn W l (φ + r • f) : ℝ) : ℂ) := fun a r => by
      rw [idx, sum_sigma]
    simp only [h3] at h2
    exact h2
  · simp only [lin_idx, Complex.exp_sum]
    have h3 : ∀ l ∈ A, D2at (fun s : ℝ => Complex.exp
        (((-∑ x ∈ kids L {l}, B.Vt x (φ + s • f) : ℝ) : ℂ) +
          ∑ W ∈ sm L l, y ⟨l, W⟩ * ((B.Fn W l (φ + s • f) : ℝ) : ℂ))) 0 := by
      intro l _
      refine (D2at.add ?_ (D2at.sum _ fun W _ => (d2at_const _ _).mul
        ((nice_Fn W l).d2 φ f 0))).cexp
      have h4 : F.Nice (kids L {l}) fun φ => -∑ x ∈ kids L {l}, B.Vt x φ :=
        (Nice.sum _ fun x hx => (B.nice_Vt x).mono (singleton_subset_iff.2 hx)).neg
      exact h4.d2 φ f 0
    calc _ ≤ _ := J_prod_le A h3
      _ ≤ ∏ l ∈ A, (4 * F.G l φ) := prod_le_prod (fun _ _ => J_nonneg _ _) fun l hl =>
          hE.B11 l (hA l hl) (fun W => y ⟨l, W⟩)
            (fun W hW => hy ⟨l, W⟩ (mem_sigma.2 ⟨hl, hW⟩)) φ f (hf l hl)
      _ = _ := by rw [prod_mul_distrib, prod_const]

end Bulk

end

end Flow

end ConformalPhi4
