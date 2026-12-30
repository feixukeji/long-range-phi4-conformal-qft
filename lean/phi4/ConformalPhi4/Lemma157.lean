/-
**引理 15.7**（局部插入）。

`S` 是第 0 层的聚合物，`𝒪` 是只依赖 `S` 上的场的泛函，`N(𝒪 e^{-V(S)}) ≤ c`。存在常数 `c_∞`，只依赖
`𝒪`、`S` 与体的流，使得对一切水平族 `Ω`、一切正则的 `Φ`，只要 `S` 在 `Ω_1` 中且其中一点属于 `Ω_K`，

  `|Z_𝔈(Φ)^{-1} ∫ 𝒪 e^{-V} - c_∞| ≤ C θ^K`，

`C` 只依赖 `c`、`|S|` 与参数。前提只有：体的流的定义（`IsFlow`）、附录 B 的估计（`Est`、`EstT`）、
参数的小性。
-/
import ConformalPhi4.InsEnd

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace Bulk

variable {B : Bulk F} {Om Om' : ℕ → Finset (Fin 3 → ℤ)} {V0 V0' : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R lam K₀ M₁ M a β n T τ θ Cp ν n₀ : ℝ} {w₀ : Finset Blk → 𝔽 → ℝ} {i : ℕ}

attribute [local irreducible] Dg

/-! ### 流的局部性 -/

/-- 插入的流与提出的常数的局部性。 -/
theorem Wq_local (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀) (hR : 2 < R)
    (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν)
    (hn : 0 < n₀) (h : Levels L Om) (h' : Levels L Om') (h0 : x₀ ∈ act Om 0) (h0' : x₀ ∈ act Om' 0)
    (hw : ∃ ω, InsF F Om x₀ M₁ 0 w₀ ω n₀) : ∀ i, yv L Om x₀ (i + 1) ∈ act Om (i + 1) →
      yv L Om' x₀ (i + 1) ∈ act Om' (i + 1) →
      Nq L Om x₀ θ Cp n₀ i = Nq L Om' x₀ θ Cp n₀ i ∧
      ∀ Y, yv L Om x₀ i ∈ Y → Bk Om i Y → Bk Om' i Y →
        B.Wq Om V0 x₀ θ Cp n₀ ν w₀ i Y = B.Wq Om' V0' x₀ θ Cp n₀ ν w₀ i Y := by
  intro i
  induction i with
  | zero => intro _ _; exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | succ i ih =>
    intro h1 h1'
    have h2 := (yv_up (i := i + 1) h h0 h1).2
    have h2' := (yv_up (i := i + 1) h' h0' h1').2
    obtain ⟨e1, e2⟩ := ih h2 h2'
    rw [Nq, Nq, if_pos h1, if_pos h1', e1]
    refine ⟨rfl, fun Y _ hb hb' => ?_⟩
    rw [Wq, Wq, if_pos h1, if_pos h1', e1]
    obtain ⟨ω, hω⟩ := Wq_inv (V0 := V0) hB hE hE' hR h hs hp h0 hn hw i
    refine wS_local hB hE hs.s156.κ_nonneg hs.s156.p_nonneg hR h h' h0 h0' h2 h2' e2
      (fun Y hy hY => (hω.bd Y (mem_polys.2 ⟨hY.trans fun x hx => mem_tl.2 (Or.inr hx), ⟨_, hy⟩⟩) hy).1)
      hb hb'

/-- 提出的常数与水平族无关。 -/
theorem dq_local (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀) (hR : 2 < R)
    (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν)
    (hn : 0 < n₀) (h : Levels L Om) (h' : Levels L Om') (h0 : x₀ ∈ act Om 0) (h0' : x₀ ∈ act Om' 0)
    (hw : ∃ ω, InsF F Om x₀ M₁ 0 w₀ ω n₀) (h1 : yv L Om x₀ (i + 2) ∈ act Om (i + 2))
    (h1' : yv L Om' x₀ (i + 2) ∈ act Om' (i + 2)) :
    B.dq Om V0 x₀ θ Cp n₀ ν w₀ i = B.dq Om' V0' x₀ θ Cp n₀ ν w₀ i := by
  have h2 := (yv_up (i := i + 1) h h0 h1).2
  have h2' := (yv_up (i := i + 1) h' h0' h1').2
  obtain ⟨_, e2⟩ := Wq_local (V0 := V0) (V0' := V0') (n₀ := n₀) (w₀ := w₀) hB hE hE' hR hs hp hn h h'
    h0 h0' hw i h2 h2'
  obtain ⟨ω, hω⟩ := Wq_inv (V0 := V0) hB hE hE' hR h hs hp h0 hn hw i
  rw [dq, dq, if_pos h1, if_pos h1']
  exact dc_local h h' h0 h0' h1 h1' e2
    fun Y hy hY => (hω.bd Y (mem_polys.2 ⟨hY.trans fun x hx => mem_tl.2 (Or.inr hx), ⟨_, hy⟩⟩) hy).1

/-! ### 范数的界 -/

lemma Nq_act (h : Levels L Om) (h0 : x₀ ∈ act Om 0) : ∀ i, yv L Om x₀ (i + 1) ∈ act Om (i + 1) →
    Nq L Om x₀ θ Cp n₀ i = θ ^ i * n₀
  | 0, _ => by rw [Nq, pow_zero, one_mul]
  | i + 1, h1 => by
    rw [Nq, if_pos h1, Nq_act h h0 i (yv_up (i := i + 1) h h0 h1).2]; ring

lemma Nq_tail (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν) (hn : 0 < n₀) (h : Levels L Om)
    (h0 : x₀ ∈ act Om 0) {k : ℕ} (hk : yv L Om x₀ (k + 1) ∈ act Om (k + 1)) {i : ℕ} (hi : k ≤ i) :
    Nq L Om x₀ θ Cp n₀ i ≤ Cp * (θ ^ k * n₀) := by
  have hθ := hp.θ_pos
  have hC := hp.Cp_ge
  have hpos : 0 < θ ^ k * n₀ := by positivity
  have key : Nq L Om x₀ θ Cp n₀ i ≤
      (if yv L Om x₀ (i + 1) ∈ act Om (i + 1) then 1 else Cp) * (θ ^ k * n₀) := by
    induction i, hi using Nat.le_induction with
    | base => rw [if_pos hk, one_mul, Nq_act h h0 k hk]
    | succ i hi ih =>
      have hN := Nq_pos (L := L) (Om := Om) (x₀ := x₀) hp hn i
      rw [Nq]
      by_cases h1 : yv L Om x₀ (i + 2) ∈ act Om (i + 2)
      · rw [if_pos h1, if_pos h1]
        rw [if_pos (yv_up (i := i + 1) h h0 h1).2] at ih
        exact (mul_le_of_le_one_left hN.le hp.θ_lt.le).trans ih
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : yv L Om x₀ (i + 1) ∈ act Om (i + 1)
        · rw [if_pos h2, one_mul] at ih
          rw [if_pos h2]
          exact mul_le_mul_of_nonneg_left ih (by linarith)
        · rw [if_neg h2] at ih ⊢; exact ih
  refine key.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
  split_ifs
  · exact hC
  · exact le_rfl

/-! ### 初始的插入 -/

/-- 可以放 `𝒪` 的水平族与裸作用量：`S` 在 `Ω_1` 中，`Ω_1` 中的裸作用量是体的。 -/
structure Dom (B : Bulk F) (S : Finset Blk) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ) :
    Prop where
  lev : Levels L Om
  nice : ∀ x, F.Nice {x} (V0 x)
  bulk : ∀ x ∈ mg L Om 0, V0 x = B.V x
  sub : S ⊆ mg L Om 0

/-- 初始的加权和。 -/
noncomputable def n0 (M₁ c : ℝ) (S : Finset Blk) : ℝ := (M₁ ^ 2) ^ S.card * c

lemma w₀_ins (hM : 1 ≤ M₁) {𝒪 : 𝔽 → ℝ} {S : Finset Blk} {c : ℝ} (hc : 0 < c)
    (hS : Conn (Tch L) S) (hxS : x₀ ∈ S)
    (h𝒪 : F.Bd S (fun φ => 𝒪 φ * ∏ x ∈ S, Real.exp (-B.V x φ)) c) (hm : S ⊆ mg L Om 0) :
    ∃ ω, InsF F Om x₀ M₁ 0 (B.w₀O 𝒪 S) ω (n0 M₁ c S) := by
  refine ⟨fun X => if X = S then c else 0, ⟨fun X => ?_, fun X hX => ?_, fun X x hx _ hxm => ?_, ?_⟩,
    fun X _ _ => ?_, fun X hX => ?_, fun X hX => ?_⟩
  · split_ifs; exacts [hc.le, le_rfl]
  · exact if_neg fun he : X = S => hX (he ▸ hS)
  · exact if_neg fun he : X = S => hxm (hm (he ▸ hx))
  · have hSm : S ∈ (tl L Om 0).powerset.filter (fun X => yv L Om x₀ 0 ∈ X) :=
      mem_filter.2 ⟨mem_powerset.2 fun x hx => mem_tl.2 (Or.inr (mg_act (hm hx))), hxS⟩
    rw [sum_eq_single_of_mem S hSm fun X _ hne => by rw [if_neg hne, mul_zero], if_pos rfl, n0,
      gw_const (c := M₁ ^ 2) fun x hx => by rw [γl, if_pos (mg_act (hm hx))]]
  · by_cases he : X = S
    · subst he
      have h1 : B.w₀O 𝒪 X X = fun φ => 𝒪 φ * ∏ x ∈ X, Real.exp (-B.V x φ) := by
        funext φ; rw [w₀O, if_pos rfl]
      rw [h1, if_pos rfl]; exact h𝒪
    · have h1 : B.w₀O 𝒪 S X = fun _ => 0 := by funext φ; rw [w₀O, if_neg he]
      rw [h1, if_neg he]; exact (normSys F).zero X
  · have he : X ≠ S := fun he => hX (he ▸ mem_polys.2
      ⟨fun x hx => mem_tl.2 (Or.inr (mg_act (hm hx))), hS.1⟩)
    funext φ; rw [w₀O, if_neg he]; rfl
  · have he : X ≠ S := fun he => hX (he ▸ hS)
    funext φ; rw [w₀O, if_neg he]; rfl

/-! ### 极限的常数 -/

variable (B) in
/-- 第 `i` 步提出的常数，体的流中的值。 -/
noncomputable def aInf (θ Cp n₀ ν : ℝ) (𝒪 : 𝔽 → ℝ) (S : Finset Blk) (x₀ : Blk) (i : ℕ) : ℝ :=
  if H : ∃ p : (ℕ → Finset (Fin 3 → ℤ)) × (Blk → 𝔽 → ℝ), B.Dom S p.1 p.2 ∧
      yv L p.1 x₀ (i + 2) ∈ act p.1 (i + 2) then
    B.dq H.choose.1 H.choose.2 x₀ θ Cp n₀ ν (B.w₀O 𝒪 S) i else 0

section
variable {𝒪 : 𝔽 → ℝ} {S : Finset Blk} {c : ℝ}

lemma Dom.x0 (h : B.Dom S Om V0) (hxS : x₀ ∈ S) : x₀ ∈ act Om 0 := mg_act (h.sub hxS)

lemma aInf_eq (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀) (hR : 2 < R)
    (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν)
    (hc : 0 < c) (hS : Conn (Tch L) S) (hxS : x₀ ∈ S)
    (h𝒪 : F.Bd S (fun φ => 𝒪 φ * ∏ x ∈ S, Real.exp (-B.V x φ)) c) (hD : B.Dom S Om V0)
    (h1 : yv L Om x₀ (i + 2) ∈ act Om (i + 2)) :
    B.dq Om V0 x₀ θ Cp (n0 M₁ c S) ν (B.w₀O 𝒪 S) i = B.aInf θ Cp (n0 M₁ c S) ν 𝒪 S x₀ i := by
  have H : ∃ p : (ℕ → Finset (Fin 3 → ℤ)) × (Blk → 𝔽 → ℝ), B.Dom S p.1 p.2 ∧
      yv L p.1 x₀ (i + 2) ∈ act p.1 (i + 2) := ⟨(Om, V0), hD, h1⟩
  obtain ⟨h2, h3⟩ := H.choose_spec
  have hn : 0 < n0 M₁ c S := by have := hs.M1; unfold n0; positivity
  rw [aInf, dif_pos H]
  exact dq_local hB hE hE' hR hs hp hn hD.lev h2.lev (hD.x0 hxS) (h2.x0 hxS)
    (w₀_ins hs.M1 hc hS hxS h𝒪 hD.sub) h1 h3

lemma aInf_bd (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀) (hR : 2 < R)
    (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν)
    (hc : 0 < c) (hS : Conn (Tch L) S) (hxS : x₀ ∈ S)
    (h𝒪 : F.Bd S (fun φ => 𝒪 φ * ∏ x ∈ S, Real.exp (-B.V x φ)) c) (i : ℕ) :
    |B.aInf θ Cp (n0 M₁ c S) ν 𝒪 S x₀ i| ≤ 2 ^ 16 * (θ ^ i * n0 M₁ c S) := by
  have hn : 0 < n0 M₁ c S := by have := hs.M1; unfold n0; positivity
  have hθ := hp.θ_pos
  by_cases H : ∃ p : (ℕ → Finset (Fin 3 → ℤ)) × (Blk → 𝔽 → ℝ), B.Dom S p.1 p.2 ∧
      yv L p.1 x₀ (i + 2) ∈ act p.1 (i + 2)
  · obtain ⟨p, h2, h3⟩ := H
    rw [← aInf_eq hB hE hE' hR hs hp hc hS hxS h𝒪 h2 h3]
    have h4 := dq_bd (V0 := p.2) hB hE hE' hR h2.lev hs hp (h2.x0 hxS) hn
      (w₀_ins hs.M1 hc hS hxS h𝒪 h2.sub) i
    rwa [Nq_act h2.lev (h2.x0 hxS) i (yv_up (i := i + 1) h2.lev (h2.x0 hxS) h3).2] at h4
  · rw [aInf, dif_neg H, abs_zero]; positivity

variable (B) in
/-- **`c_∞(𝒪)`**。 -/
noncomputable def cInf (θ Cp n₀ ν : ℝ) (𝒪 : 𝔽 → ℝ) (S : Finset Blk) (x₀ : Blk) : ℝ :=
  ∑' i, B.aInf θ Cp n₀ ν 𝒪 S x₀ i

/-- **引理 15.7，锚块在深处的情形。** -/
theorem lemma_15_7_anchor {C₁ ρ : ℝ} (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀)
    (hR : 2 < R) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β)
    (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν) (he : SmallEnd L C₁ M₁ β ρ)
    (hc : 0 < c) (hS : Conn (Tch L) S) (hxS : x₀ ∈ S)
    (h𝒪 : F.Bd S (fun φ => 𝒪 φ * ∏ x ∈ S, Real.exp (-B.V x φ)) c) (hD : B.Dom S Om V0) {j k : ℕ}
    (hj : 1 ≤ j) (hkj : k ≤ j) (hk : yv L Om x₀ (k + 1) ∈ act Om (k + 1)) {Φ : 𝔽}
    (hΦ : B.Reg C₁ (tl L Om j) Φ) :
    0 < B.Zi Om V0 j Φ ∧
      |B.ZO Om V0 𝒪 j Φ / B.Zi Om V0 j Φ - B.cInf θ Cp (n0 M₁ c S) ν 𝒪 S x₀| ≤
        (Cp + 2 ^ 16 * (1 - θ)⁻¹) * n0 M₁ c S * θ ^ k := by
  have hκ := hs.s156.κ_nonneg
  have hcP := hs.s156.p_nonneg
  have h := hD.lev
  have h0 := hD.x0 hxS
  have hn : 0 < n0 M₁ c S := by have := hs.M1; unfold n0; positivity
  have hw := w₀_ins (Om := Om) hs.M1 hc hS hxS h𝒪 hD.sub
  have hθ := hp.θ_pos
  have hθ1 : 0 < 1 - θ := by linarith [hp.θ_lt]
  set N := n0 M₁ c S with hN
  obtain ⟨ω, hω⟩ := Wq_inv (V0 := V0) hB hE hE' hR h hs hp h0 hn hw j
  obtain ⟨hZ, hI⟩ := InsZ_end hB hE hR h hs he h0 hD.nice hj hω hΦ
  have hZi := Zi_eq hB hE hκ hcP hR h hD.nice hD.bulk j Φ
  have hZi0 : 0 < B.Zi Om V0 j Φ := by rw [hZi]; exact mul_pos (Real.exp_pos _) hZ
  refine ⟨hZi0, ?_⟩
  set cJ := ∑ i ∈ range j, B.dq Om V0 x₀ θ Cp N ν (B.w₀O 𝒪 S) i with hcJ
  have hrat : B.ZO Om V0 𝒪 j Φ / B.Zi Om V0 j Φ =
      cJ + B.InsZ Om V0 x₀ j (B.Wq Om V0 x₀ θ Cp N ν (B.w₀O 𝒪 S) j) Φ / B.ZZ Om V0 j Φ := by
    rw [ZO_eq hB hE hE' hR h hs hp h0 hn hD.nice hD.bulk hD.sub hxS hw j Φ, hZi]
    rw [mul_div_mul_left _ _ (Real.exp_pos (-B.EΩ Om j)).ne', add_div, mul_div_cancel_right₀ _ hZ.ne']
  have hend : |B.InsZ Om V0 x₀ j (B.Wq Om V0 x₀ θ Cp N ν (B.w₀O 𝒪 S) j) Φ / B.ZZ Om V0 j Φ| ≤
      Cp * (θ ^ k * N) := by
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    exact hI.trans (mul_le_mul_of_nonneg_right (Nq_tail hp hn h h0 hk hkj) hZ.le)
  -- 常数的尾和
  set A := B.aInf θ Cp N ν 𝒪 S x₀ with hA
  set b : ℕ → ℝ := fun i => A i - if i < j then B.dq Om V0 x₀ θ Cp N ν (B.w₀O 𝒪 S) i else 0 with hb
  have hAb := aInf_bd (B := B) hB hE hE' hR hs hp hc hS hxS h𝒪
  have hAs : Summable A := by
    refine Summable.of_norm_bounded (g := fun i => 2 ^ 16 * (θ ^ i * N)) ?_ fun i => hAb i
    exact ((summable_geometric_of_lt_one hθ.le hp.θ_lt).mul_right N).mul_left _
  have hds : Summable fun i => if i < j then B.dq Om V0 x₀ θ Cp N ν (B.w₀O 𝒪 S) i else 0 :=
    summable_of_ne_finset_zero (s := range j) fun i hi => if_neg fun h2 => hi (mem_range.2 h2)
  have hcJ' : ∑' i, (if i < j then B.dq Om V0 x₀ θ Cp N ν (B.w₀O 𝒪 S) i else 0) = cJ := by
    rw [tsum_eq_sum (s := range j) fun i hi => if_neg fun h2 => hi (mem_range.2 h2)]
    exact sum_congr rfl fun i hi => if_pos (mem_range.1 hi)
  have hbs : Summable b := hAs.sub hds
  have hbt : ∑' i, b i = B.cInf θ Cp N ν 𝒪 S x₀ - cJ := by
    rw [hAs.tsum_sub hds, hcJ']; rfl
  have hbi : ∀ i, |b i| ≤ 2 ^ 16 * (θ ^ i * N) := by
    intro i
    simp only [hb]
    split_ifs with h1
    · by_cases h2 : yv L Om x₀ (i + 2) ∈ act Om (i + 2)
      · rw [hA, aInf_eq hB hE hE' hR hs hp hc hS hxS h𝒪 hD h2, sub_self, abs_zero]; positivity
      · rw [dq, if_neg h2, sub_zero]; exact hAb i
    · rw [sub_zero]; exact hAb i
  have hb0 : ∀ i ∈ range k, b i = 0 := by
    intro i hi
    have h1 := mem_range.1 hi
    have h2 := yv_down h h0 hk (i + 2) (by omega)
    simp only [hb]
    rw [if_pos (by omega), hA, aInf_eq hB hE hE' hR hs hp hc hS hxS h𝒪 hD h2, sub_self]
  have hbsum : |∑' i, b i| ≤ 2 ^ 16 * (1 - θ)⁻¹ * N * θ ^ k := by
    rw [← hbs.sum_add_tsum_nat_add k, sum_eq_zero hb0, zero_add]
    have hg : HasSum (fun i => 2 ^ 16 * N * θ ^ k * θ ^ i) (2 ^ 16 * N * θ ^ k * (1 - θ)⁻¹) :=
      (hasSum_geometric_of_lt_one hθ.le hp.θ_lt).mul_left _
    have h5 : ‖∑' i, b (i + k)‖ ≤ 2 ^ 16 * N * θ ^ k * (1 - θ)⁻¹ :=
      tsum_of_norm_bounded hg fun i => by
        refine (hbi (i + k)).trans (le_of_eq ?_)
        rw [pow_add]; ring
    rw [Real.norm_eq_abs] at h5
    exact h5.trans (le_of_eq (by ring))
  have hcInf : B.cInf θ Cp N ν 𝒪 S x₀ = cJ + ∑' i, b i := by rw [hbt]; ring
  rw [hrat, hcInf]
  set I := B.InsZ Om V0 x₀ j (B.Wq Om V0 x₀ θ Cp N ν (B.w₀O 𝒪 S) j) Φ / B.ZZ Om V0 j Φ
  have e1 : cJ + I - (cJ + ∑' i, b i) = I - ∑' i, b i := by ring
  rw [e1]
  refine (abs_sub _ _).trans ((add_le_add hend hbsum).trans (le_of_eq (by ring)))

/-! ### `S` 中任一点在深处 -/

/-- 除以 `L` 取整使距离收缩。 -/
lemma par_contract (hodd : Odd L) (hL : 180 ≤ L) (a b : Fin 3 → ℤ) (k : Fin 3) {d : ℤ}
    (hd : |a k - b k| ≤ d) : |par L a k - par L b k| ≤ 2 ∨ |par L a k - par L b k| + 1 ≤ d := by
  have h1 : 2 * |a k - L * par L a k| ≤ L - 1 := par_bound hodd (a k)
  have h2 : 2 * |b k - L * par L b k| ≤ L - 1 := par_bound hodd (b k)
  have hLz : (180 : ℤ) ≤ L := by exact_mod_cast hL
  set u := par L a k
  set v := par L b k
  have h3 : (L : ℤ) * |u - v| ≤ d + L - 1 := by
    have e1 : (L : ℤ) * (u - v) = -(a k - L * u) + (a k - b k) + (b k - L * v) := by ring
    have h4 : |(L : ℤ) * (u - v)| ≤ |a k - L * u| + |a k - b k| + |b k - L * v| := by
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
      rw [abs_neg]
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℤ) < L)] at h4
    linarith
  by_contra h5
  push Not at h5
  obtain ⟨h6, h7⟩ := h5
  nlinarith

lemma iter_near (hodd : Odd L) (hL : 180 ≤ L) (x y : Blk) {d : ℤ} (hd : ∀ k, |x.pos k - y.pos k| ≤ d)
    (k : Fin 3) : ∀ j : ℕ, |((up (L := L))^[j] x).pos k - ((up (L := L))^[j] y).pos k| ≤ 2 ∨
      |((up (L := L))^[j] x).pos k - ((up (L := L))^[j] y).pos k| + j ≤ d
  | 0 => Or.inr (by simpa using hd k)
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    show |par L _ k - par L _ k| ≤ 2 ∨ |par L _ k - par L _ k| + ((j + 1 : ℕ) : ℤ) ≤ d
    rcases iter_near hodd hL x y hd k j with h1 | h1
    · rcases par_contract hodd hL _ _ k h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inl (by linarith)
    · rcases par_contract hodd hL _ _ k (le_sub_iff_add_le.2 h1) with h2 | h2
      · exact Or.inl h2
      · refine Or.inr ?_
        push_cast; linarith

/-- 祖先活跃时，锚块就是祖先。 -/
lemma yv_iter (h : Levels L Om) (h0 : x₀ ∈ act Om 0) : ∀ k, (up (L := L))^[k] x₀ ∈ act Om k →
    yv L Om x₀ k = (up (L := L))^[k] x₀
  | 0, _ => rfl
  | k + 1, h1 => by
    rw [Function.iterate_succ_apply'] at h1 ⊢
    obtain ⟨h2, h3⟩ := mem_act.1 h1
    have h4 : ((up (L := L))^[k] x₀).lev = k := by simpa [up] using h2
    have h5 := h.child h3
    have h6 := yv_iter h h0 k (mem_act.2 ⟨h4, h5⟩)
    rw [yv, h6, cls_mg (mem_mg.2 ⟨h4, h5, h3⟩)]

/-- `S` 中一点的第 `K` 层祖先活跃，`K` 大，则任一点的第 `K-1` 层祖先活跃。 -/
lemma deep_move (h : Levels L Om) (hS : Conn (Tch L) S) (hS0 : ∀ x ∈ S, x.lev = 0) {x₁ : Blk}
    (hx₁ : x₁ ∈ S) (hx₀ : x₀ ∈ S) {k : ℕ} (hk : 2 * S.card ≤ k)
    (h1 : (up (L := L))^[k + 1] x₁ ∈ act Om (k + 1)) : (up (L := L))^[k] x₀ ∈ act Om k := by
  have hL := h.large
  have hLz : (180 : ℤ) ≤ L := by exact_mod_cast hL
  have hd : ∀ m, |x₀.pos m - x₁.pos m| ≤ 2 * (S.card : ℤ) := by
    intro m
    obtain ⟨l, h1, h2, h3⟩ := Walk.exists_walk (T := Tch L) (fun _ _ => tch_symm) hS
    have h4 : (l.map Blk.pos).IsChain Touch := by
      rw [List.isChain_map]
      refine h1.imp_of_mem_imp fun a b ha hb hab => ?_
      have h5 : a = ⟨0, a.pos⟩ := Blk.ext (hS0 a ((h2 a).1 ha)) rfl
      have h6 : b = ⟨0, b.pos⟩ := Blk.ext (hS0 b ((h2 b).1 hb)) rfl
      rw [h5, h6] at hab
      exact (tch_same h.odd.pos 0 _ _).1 hab
    have h5 := chain_near _ h4 x₀.pos (List.mem_map_of_mem ((h2 x₀).2 hx₀)) x₁.pos
      (List.mem_map_of_mem ((h2 x₁).2 hx₁)) m
    rw [List.length_map] at h5
    have h6 : (l.length : ℤ) + 1 ≤ 2 * S.card := by exact_mod_cast h3
    linarith
  obtain ⟨_, h2⟩ := mem_act.1 h1
  rw [Function.iterate_succ_apply'] at h2
  refine mem_act.2 ⟨by rw [(iter_up h x₀ k).1, hS0 x₀ hx₀, zero_add], h.nest k _ h2 _ fun m => ?_⟩
  have h3 : |((up (L := L))^[k] x₀).pos m - ((up (L := L))^[k] x₁).pos m| ≤ 2 := by
    rcases iter_near h.odd hL x₀ x₁ hd m k with h4 | h4
    · exact h4
    · have h5 : 2 * (S.card : ℤ) ≤ k := by exact_mod_cast hk
      have := abs_nonneg (((up (L := L))^[k] x₀).pos m - ((up (L := L))^[k] x₁).pos m)
      linarith
  have h4 := par_bound h.odd (((up (L := L))^[k] x₁).pos m)
  have h5 := abs_sub_le (((up (L := L))^[k] x₀).pos m) (((up (L := L))^[k] x₁).pos m)
    (L * par L ((up (L := L))^[k] x₁).pos m)
  have h6 : 2 * |((up (L := L))^[k] x₁).pos m - L * par L ((up (L := L))^[k] x₁).pos m| ≤ L - 1 := h4
  show |((up (L := L))^[k] x₀).pos m - L * par L ((up (L := L))^[k] x₁).pos m| ≤ 10 * L
  linarith

/-- (15.13) 中的常数，只依赖 `c`、`|S|` 与参数。 -/
noncomputable def C157 (Cp θ M₁ c : ℝ) (S : Finset Blk) : ℝ :=
  (Cp + 2 ^ 16 * (1 - θ)⁻¹) * n0 M₁ c S * θ⁻¹ ^ (2 * S.card + 2)

/-- `c_∞(𝒪)` 的界，对平移一致。 -/
lemma cInf_bd (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀) (hR : 2 < R)
    (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν)
    (hc : 0 < c) (hS : Conn (Tch L) S) (hxS : x₀ ∈ S)
    (h𝒪 : F.Bd S (fun φ => 𝒪 φ * ∏ x ∈ S, Real.exp (-B.V x φ)) c) :
    |B.cInf θ Cp (n0 M₁ c S) ν 𝒪 S x₀| ≤ C157 Cp θ M₁ c S := by
  have hθ := hp.θ_pos
  have hθ1 : 0 < 1 - θ := by linarith [hp.θ_lt]
  have hn : 0 < n0 M₁ c S := by have := hs.M1; unfold n0; positivity
  have hθi : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 hp.θ_lt.le
  have hg : HasSum (fun i : ℕ => 2 ^ 16 * (θ ^ i * n0 M₁ c S)) (2 ^ 16 * ((1 - θ)⁻¹ * n0 M₁ c S)) :=
    ((hasSum_geometric_of_lt_one hθ.le hp.θ_lt).mul_right _).mul_left _
  have h1 := tsum_of_norm_bounded hg fun i => by
    rw [Real.norm_eq_abs]; exact aInf_bd (B := B) hB hE hE' hR hs hp hc hS hxS h𝒪 i
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have hCp : 0 ≤ Cp := by have := hp.Cp_ge; positivity
  have h2 : 1 ≤ θ⁻¹ ^ (2 * S.card + 2) := one_le_pow₀ hθi
  have h3 : 0 ≤ (Cp + 2 ^ 16 * (1 - θ)⁻¹) * n0 M₁ c S := by positivity
  rw [C157]
  refine le_trans ?_ (le_mul_of_one_le_right h3 h2)
  have := mul_nonneg hCp hn.le
  linarith

/-- **引理 15.7。** `c_∞` 与 `Ω`、边界的势 `V0`、外场 `Φ` 都无关，且有与 `S` 的位置无关的界。
（`c_∞` 等于无穷体积临界测度下 `𝒪` 的期望这一点没有在这里证。） -/
theorem lemma_15_7 {C₁ ρ : ℝ} (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀)
    (hR : 2 < R) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β)
    (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν) (he : SmallEnd L C₁ M₁ β ρ)
    (hc : 0 < c) (hS : Conn (Tch L) S)
    (h𝒪 : F.Bd S (fun φ => 𝒪 φ * ∏ x ∈ S, Real.exp (-B.V x φ)) c) :
    ∃ cinf : ℝ, |cinf| ≤ C157 Cp θ M₁ c S ∧ ∀ (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ), B.Dom S Om V0 →
      ∀ j K : ℕ, 1 ≤ j → K ≤ j → (∃ x₁ ∈ S, (up (L := L))^[K] x₁ ∈ act Om K) →
      ∀ Φ, B.Reg C₁ (tl L Om j) Φ → 0 < B.Zi Om V0 j Φ ∧
        |B.ZO Om V0 𝒪 j Φ / B.Zi Om V0 j Φ - cinf| ≤ C157 Cp θ M₁ c S * θ ^ K := by
  obtain ⟨x₀, hx₀⟩ := hS.1
  refine ⟨B.cInf θ Cp (n0 M₁ c S) ν 𝒪 S x₀, cInf_bd hB hE hE' hR hs hp hc hS hx₀ h𝒪,
    fun Om V0 hD j K hj hKj ⟨x₁, hx₁, h1⟩ Φ hΦ => ?_⟩
  have h := hD.lev
  have h0 := hD.x0 hx₀
  have hS0 : ∀ x ∈ S, x.lev = 0 := fun x hx => (mem_mg.1 (hD.sub hx)).1
  have hθ := hp.θ_pos
  have hθ1 : 0 < 1 - θ := by linarith [hp.θ_lt]
  have hn : 0 < n0 M₁ c S := by have := hs.M1; unfold n0; positivity
  have hC0 : 0 < (Cp + 2 ^ 16 * (1 - θ)⁻¹) * n0 M₁ c S := by
    have := hp.Cp_ge; positivity
  have hθi : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 hp.θ_lt.le
  have hm : 1 ≤ S.card := card_pos.2 hS.1
  -- 统一的比较
  have fin : ∀ k, K ≤ k + (2 * S.card + 2) →
      (Cp + 2 ^ 16 * (1 - θ)⁻¹) * n0 M₁ c S * θ ^ k ≤ C157 Cp θ M₁ c S * θ ^ K := by
    intro k hk
    rw [C157, mul_assoc _ (θ⁻¹ ^ _)]
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    have h2 : θ ^ (k + (2 * S.card + 2)) ≤ θ ^ K := pow_le_pow_of_le_one hθ.le hp.θ_lt.le hk
    calc θ ^ k = θ⁻¹ ^ (2 * S.card + 2) * θ ^ (k + (2 * S.card + 2)) := by
          rw [inv_pow, pow_add θ k, mul_comm (θ ^ k), ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ hθ.ne'), one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  by_cases hK : 2 * S.card + 1 ≤ K
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
    have h2 := deep_move h hS hS0 hx₁ hx₀ (k := k + 1) (by omega) h1
    have h3 := yv_iter h h0 (k + 1) h2
    obtain ⟨h4, h5⟩ := lemma_15_7_anchor hB hE hE' hR hs hp he hc hS hx₀ h𝒪 hD hj
      (k := k) (by omega) (h3 ▸ h2) hΦ
    exact ⟨h4, h5.trans (fin k (by omega))⟩
  · have h2 : yv L Om x₀ (0 + 1) ∈ act Om (0 + 1) := (yv_act_iff h h0 0).2 (hD.sub hx₀)
    obtain ⟨h4, h5⟩ := lemma_15_7_anchor hB hE hE' hR hs hp he hc hS hx₀ h𝒪 hD hj
      (k := 0) (by omega) h2 hΦ
    exact ⟨h4, h5.trans (fin 0 (by omega))⟩

/-- 推论：沿任意一列停止尺度，只要 `S` 处的停止尺度趋于无穷，`𝒪` 的条件期望就趋于同一个 `c_∞`。 -/
theorem lemma_15_7_lim {C₁ ρ : ℝ} (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀)
    (hR : 2 < R) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β)
    (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν) (he : SmallEnd L C₁ M₁ β ρ)
    (hc : 0 < c) (hS : Conn (Tch L) S)
    (h𝒪 : F.Bd S (fun φ => 𝒪 φ * ∏ x ∈ S, Real.exp (-B.V x φ)) c) :
    ∃ cinf : ℝ, |cinf| ≤ C157 Cp θ M₁ c S ∧
      ∀ (Om : ℕ → ℕ → Finset (Fin 3 → ℤ)) (V0 : ℕ → Blk → 𝔽 → ℝ) (j K : ℕ → ℕ) (Φ : ℕ → 𝔽),
        (∀ n, B.Dom S (Om n) (V0 n)) → (∀ n, 1 ≤ j n ∧ K n ≤ j n) →
        (∀ n, ∃ x₁ ∈ S, (up (L := L))^[K n] x₁ ∈ act (Om n) (K n)) →
        (∀ n, B.Reg C₁ (tl L (Om n) (j n)) (Φ n)) → Filter.Tendsto K Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n => B.ZO (Om n) (V0 n) 𝒪 (j n) (Φ n) / B.Zi (Om n) (V0 n) (j n) (Φ n))
          Filter.atTop (nhds cinf) := by
  obtain ⟨cinf, h1, h2⟩ := lemma_15_7 hB hE hE' hR hs hp he hc hS h𝒪
  refine ⟨cinf, h1, fun Om V0 j K Φ hD hj hK hΦ hT => ?_⟩
  have h3 : Filter.Tendsto (fun n => C157 Cp θ M₁ c S * θ ^ K n) Filter.atTop (nhds 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.θ_pos.le hp.θ_lt).comp hT).const_mul (C157 Cp θ M₁ c S)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h3
  rw [Real.norm_eq_abs]
  exact (h2 (Om n) (V0 n) (hD n) (j n) (K n) (hj n).1 (hj n).2 (hK n) (Φ n) (hΦ n)).2

end

end Bulk

end

end Flow

end ConformalPhi4
