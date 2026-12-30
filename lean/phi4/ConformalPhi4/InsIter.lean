/-
引理 15.7：逐层迭代。

* `gas_int`：一步的被积函数可积；
* `Wq`、`Nq`、`cq`：插入的流、它的范数的界、提出的常数之和。锚块的第 `i+2` 层祖先活跃时提取常数并收缩，
  否则不提取；
* `Wq_inv`：`N(w_i) ≤ N_i`；
* `ZO_eq`：带插入 `𝒪` 的配分函数 `= e^{-E(Ω)} (c_i 𝒵_i + 𝒵_i[w_i])`。
-/
import ConformalPhi4.InsLocal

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

variable {B : Bulk F} {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R lam K₀ M₁ M a β n T τ : ℝ} {i : ℕ}

attribute [local irreducible] Dg

/-! ### 可积性 -/

lemma gas_int (hE : B.Est κ₀ cP R) (hcP : 0 ≤ cP) (h : Levels L Om) (i : ℕ)
    {K : Finset Blk → 𝔽 → ℝ} {k : Finset Blk → ℝ} (hk : ∀ X, 0 ≤ k X)
    (hK : ∀ X ∈ polys (tl L Om i), F.Bd X (K X) (k X)) (v e : Blk → ℝ) (φ : 𝔽) :
    Integrable (fun ω => gasOn (Tch L) (tl L Om i)
      (fun x => v x + e x * PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ x ω)
      (fun X => K X ((B.N i).fs (B.cells Om i) ω + φ))) (B.N i).P := by
  have hSD := sdV (B := B) h i
  unfold gasOn
  refine integrable_finset_sum _ fun 𝒴 h𝒴 => ?_
  obtain ⟨h3, h4⟩ := mem_fams.1 h𝒴
  simp only [prod_add, sum_mul]
  refine integrable_finset_sum _ fun 𝒮 h𝒮 => ?_
  set 𝒟 := (tl L Om i \ U 𝒴) \ 𝒮 with h𝒟
  have h𝒟' : 𝒟 ⊆ tl L Om i \ U 𝒴 := Finset.sdiff_subset
  have key : Integrable (fun ω => (∏ Y ∈ 𝒴, K Y ((B.N i).fs (B.cells Om i) ω + φ)) *
      ∏ x ∈ 𝒟, PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ x ω) (B.N i).P := by
    by_cases h5 : 𝒟 ⊆ mg L Om i
    · have h6 := (core hSD (hE.B1 i) hK hk B.nice_V B.nice_Vt hcP
        (fun x _ ζ φ f hf => hE.B4 x ζ φ f hf)
        (fun X hX => mem_polys.2 ⟨h3 X hX, h4.1 X hX⟩)
        (fun X hX Y hY hne => apart_disjoint (tch_refl h.odd.pos) (h4.2 X hX Y hY hne)) h5
        (disjoint_left.2 fun x hx => (Finset.mem_sdiff.1 (h𝒟' hx)).2) (Z := (U 𝒴 ∪ 𝒟).image (cls L Om i))
        fun x hx => mem_image_of_mem _ hx).1 φ
      refine h6.congr (Filter.Eventually.of_forall fun ω => ?_)
      show gg K B.V B.Vt 𝒴 𝒟 ((B.N i).fs (B.cells Om i) ω) φ = _
      unfold gg
      congr 1
      exact prod_congr rfl fun x hx => by rw [PS, if_pos (h5 hx)]
    · obtain ⟨x, hx, hxm⟩ := not_subset.1 h5
      have h6 : ∀ ω, (∏ Y ∈ 𝒴, K Y ((B.N i).fs (B.cells Om i) ω + φ)) *
          ∏ x ∈ 𝒟, PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ x ω = 0 := fun ω => by
        rw [prod_eq_zero hx (by rw [PS, if_neg hxm]), mul_zero]
      simp only [h6]
      exact integrable_zero _ _ _
  refine (key.const_mul ((∏ x ∈ 𝒮, v x) * ∏ x ∈ 𝒟, e x)).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [prod_mul_distrib]; ring

/-- 块权按 `vS + PS` 分解。 -/
lemma vS_PS (h : Levels L Om) (hV0 : ∀ x, F.Nice {x} (V0 x)) (hV00 : ∀ x ∈ mg L Om 0, V0 x = B.V x)
    (i : ℕ) (φ : 𝔽) {x : Blk} (hxt : x ∈ tl L Om i) (ω : (B.N i).Ω) :
    vS (mg L Om i) B.Vt (B.Vv V0) φ x + PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ x ω =
      Real.exp (-B.Vv V0 x ((B.N i).fs (B.cells Om i) ω + φ)) := by
  have hSD := sdV (B := B) h i
  have hVm : ∀ x ∈ mg L Om i, B.Vv V0 x = B.V x := by
    intro x hx
    funext ψ
    have h1 := (mem_mg.1 hx).1
    unfold Vv; split_ifs with h3
    · have : i = 0 := by omega
      subst this; rw [hV00 x hx]
    · rfl
  by_cases h3 : x ∈ mg L Om i
  · rw [vS, PS, if_pos h3, if_pos h3, Pfun, hVm x h3]; ring
  · rw [vS, PS, if_neg h3, if_neg h3, add_zero]
    refine congrArg (fun a => Real.exp (-a)) ((nice_Vv hV0 x).loc _ _ fun y hy => ?_)
    rw [mem_singleton.1 hy, map_sub_rev, add_sub_cancel_right]
    exact (B.N i).p_fs fun c hc => hSD.off x hxt h3 c hc ω

lemma ZZ_int (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (hV0 : ∀ x, F.Nice {x} (V0 x)) (hV00 : ∀ x ∈ mg L Om 0, V0 x = B.V x)
    (i : ℕ) (φ : 𝔽) :
    Integrable (fun ω => B.ZZ Om V0 i ((B.N i).fs (B.cells Om i) ω + φ)) (B.N i).P := by
  have hρ : 0 ≤ ρR R := by
    have : 0 < R - 1 := by linarith
    unfold ρR; positivity
  have h2 : (0 : ℝ) ≤ 2 ^ Dg L := pow_nonneg (by norm_num) _
  refine (gas_int hE hcP h i (ks_nonneg hκ h2 hcP hρ i) (Kv_bd (V0 := V0) hB hE hκ hcP hR h i)
    (vS (mg L Om i) B.Vt (B.Vv V0) φ) (fun _ => 1) φ).congr (Filter.Eventually.of_forall fun ω => ?_)
  refine sum_congr rfl fun 𝒴 _ => ?_
  congr 1
  refine prod_congr rfl fun x hx => ?_
  beta_reduce
  rw [one_mul]
  exact vS_PS h hV0 hV00 i φ (Finset.mem_sdiff.1 hx).1 ω

lemma InsZ_int (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (hV0 : ∀ x, F.Nice {x} (V0 x)) (hV00 : ∀ x ∈ mg L Om 0, V0 x = B.V x)
    {w : Finset Blk → 𝔽 → ℝ} {ω : Finset Blk → ℝ} (hw : InsF F Om x₀ M₁ i w ω n) (φ : 𝔽) :
    Integrable (fun ω => B.InsZ Om V0 x₀ i w ((B.N i).fs (B.cells Om i) ω + φ)) (B.N i).P := by
  have hK := Kh_bd (V0 := V0) hB hE hκ hcP hR h one_pos hw
  simp only [one_mul] at hK
  refine (gas_int hE hcP h i (fun X => ?_) hK
    (z0 (yv L Om x₀ i) (vS (mg L Om i) B.Vt (B.Vv V0) φ))
    (fun x => if x = yv L Om x₀ i then 0 else 1) φ).congr (Filter.Eventually.of_forall fun ω => ?_)
  · have := kI1_nonneg (L := L) (x₀ := x₀) (Om := Om) (i := i) hκ hcP hR one_pos hw.num.nonneg X
    simpa only [one_mul] using this
  · refine sum_congr rfl fun 𝒴 _ => ?_
    congr 1
    refine prod_congr rfl fun x hx => ?_
    beta_reduce
    by_cases hxy : x = yv L Om x₀ i
    · rw [if_pos hxy, zero_mul, add_zero, hxy, z0_self, z0_self]
    · rw [if_neg hxy, one_mul, z0_ne _ hxy, z0_ne _ hxy]
      exact vS_PS h hV0 hV00 i φ (Finset.mem_sdiff.1 hx).1 ω

/-! ### 插入的流 -/

/-- 范数的界。 -/
noncomputable def Nq (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (x₀ : Blk) (θ Cp n₀ : ℝ) : ℕ → ℝ
  | 0 => n₀
  | i + 1 => if yv L Om x₀ (i + 2) ∈ act Om (i + 2) then θ * Nq L Om x₀ θ Cp n₀ i else
      if yv L Om x₀ (i + 1) ∈ act Om (i + 1) then Cp * Nq L Om x₀ θ Cp n₀ i else Nq L Om x₀ θ Cp n₀ i

variable (B Om V0 x₀) in
/-- 插入的流。 -/
noncomputable def Wq (θ Cp n₀ ν : ℝ) (w₀ : Finset Blk → 𝔽 → ℝ) : ℕ → Finset Blk → 𝔽 → ℝ
  | 0 => w₀
  | i + 1 => if yv L Om x₀ (i + 2) ∈ act Om (i + 2) then
      B.wS Om V0 x₀ i (ν / Nq L Om x₀ θ Cp n₀ i) (Wq θ Cp n₀ ν w₀ i) else
      B.wN Om V0 x₀ i (ν / Nq L Om x₀ θ Cp n₀ i) (Wq θ Cp n₀ ν w₀ i)

variable (B Om V0 x₀) in
/-- 第 `i` 步提出的常数。 -/
noncomputable def dq (θ Cp n₀ ν : ℝ) (w₀ : Finset Blk → 𝔽 → ℝ) (i : ℕ) : ℝ :=
  if yv L Om x₀ (i + 2) ∈ act Om (i + 2) then B.dc Om x₀ i (B.Wq Om V0 x₀ θ Cp n₀ ν w₀ i) else 0

/-- 参数的条件：`τ` 大（只依赖 `L`、`θ`），`ν` 与 `β` 小，收缩因子 `≤ θ`。 -/
structure SmallIns (L : ℕ) (R lam K₀ M₁ β θ Cp τ ν : ℝ) : Prop where
  τ_pos : 0 < τ
  ν_pos : 0 < ν
  θ_pos : 0 < θ
  θ_lt : θ < 1
  β_nonneg : 0 ≤ β
  hD : Dg L * ((1 + τ) * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * ν) ≤ 1
  hDβ : 16 * Dg L * β ≤ 1
  hθ : ((1 + τ) * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * ν) / (τ * ν) + θc L R lam K₀ M₁ β ≤ θ
  hCp : (1 * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * ν) / ν ≤ Cp
  Cp_ge : 1 ≤ Cp

variable {θ Cp ν n₀ : ℝ} {w₀ : Finset Blk → 𝔽 → ℝ}

lemma InsF.mono {w : Finset Blk → 𝔽 → ℝ} {ω : Finset Blk → ℝ} {n n' : ℝ}
    (hw : InsF F Om x₀ M₁ i w ω n) (hn : n ≤ n') : InsF F Om x₀ M₁ i w ω n' :=
  ⟨⟨hw.num.nonneg, hw.num.conn, hw.num.lev0, hw.num.sum.trans hn⟩, hw.bd, hw.off, hw.conn⟩

lemma Nq_pos (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν) (hn : 0 < n₀) : ∀ i, 0 < Nq L Om x₀ θ Cp n₀ i
  | 0 => hn
  | i + 1 => by
    have h1 := Nq_pos hp hn i
    have h2 : 0 < Cp := lt_of_lt_of_le one_pos hp.Cp_ge
    rw [Nq]; split_ifs
    · exact mul_pos hp.θ_pos h1
    · exact mul_pos h2 h1
    · exact h1

/-- **逐层的界。** -/
theorem Wq_inv (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀) (hR : 2 < R)
    (h : Levels L Om) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β)
    (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν) (h0 : x₀ ∈ act Om 0) (hn : 0 < n₀)
    (hw : ∃ ω, InsF F Om x₀ M₁ 0 w₀ ω n₀) : ∀ i, ∃ ω, InsF F Om x₀ M₁ i
      (B.Wq Om V0 x₀ θ Cp n₀ ν w₀ i) ω (Nq L Om x₀ θ Cp n₀ i) := by
  intro i
  induction i with
  | zero => exact hw
  | succ i ih =>
    obtain ⟨ω, hω⟩ := ih
    have hN := Nq_pos (L := L) (Om := Om) (x₀ := x₀) hp hn i
    set N := Nq L Om x₀ θ Cp n₀ i with hNdef
    have hT : 0 < ν / N := div_pos hp.ν_pos hN
    have hTN : ν / N * N = ν := div_mul_cancel₀ _ hN.ne'
    rw [Wq, Nq, ← hNdef]
    by_cases h1 : yv L Om x₀ (i + 2) ∈ act Om (i + 2)
    · rw [if_pos h1, if_pos h1]
      have h2 := (yv_act_iff h h0 i).1 (yv_up (i := i + 1) h h0 h1).2
      obtain ⟨⟨ω', h3⟩, _⟩ := step_contract (V0 := V0) hB hE hE' hR h hs hp.β_nonneg h0 hT hp.τ_pos hω h2
        (by rw [hTN]; exact hp.hD) hp.hDβ
      refine ⟨ω', h3.mono ?_⟩
      rw [hTN]
      have h4 : ((1 + τ) * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * ν) / (τ * (ν / N)) =
          ((1 + τ) * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * ν) / (τ * ν) * N := by
        have := hp.τ_pos.ne'; have := hp.ν_pos.ne'; have := hN.ne'
        field_simp
      rw [h4, ← add_mul]
      exact mul_le_mul_of_nonneg_right hp.hθ hN.le
    · rw [if_neg h1, if_neg h1]
      obtain ⟨p1, p2⟩ := step_plain (V0 := V0) hB hE hR h hs hp.β_nonneg h0 hT hω
      rw [hTN] at p1 p2
      have hD0 : (0 : ℝ) ≤ Dg L := Nat.cast_nonneg _
      have hE1 : 1 ≤ (Real.exp 4 * 2 ^ Dg L) ^ 8 := by
        refine one_le_pow₀ ?_
        have h3 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
        have h4 : (1 : ℝ) ≤ 2 ^ Dg L := one_le_pow₀ (by norm_num)
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ _ := mul_le_mul h3 h4 zero_le_one (by linarith)
      have hD1 : Dg L * (1 * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * ν) ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ?_
          hp.β_nonneg) le_rfl) hD0) hp.hD
        linarith [hp.τ_pos]
      by_cases h2 : yv L Om x₀ (i + 1) ∈ act Om (i + 1)
      · rw [if_pos h2]
        obtain ⟨ω', h3⟩ := p1 ((yv_act_iff h h0 i).1 h2) hD1
        refine ⟨ω', h3.mono ?_⟩
        have h4 : (1 * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * ν) / (ν / N) =
            (1 * β + (Real.exp 4 * 2 ^ Dg L) ^ 8 * ν) / ν * N := by
          have := hp.ν_pos.ne'; have := hN.ne'
          field_simp
        rw [h4]
        exact mul_le_mul_of_nonneg_right hp.hCp hN.le
      · rw [if_neg h2]
        refine p2 (fun h3 => h2 ((yv_act_iff h h0 i).2 h3)) (le_trans ?_ hD1)
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hD0
        exact le_mul_of_one_le_left hp.ν_pos.le hE1

/-- 提出的常数的界。 -/
theorem dq_bd (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀) (hR : 2 < R)
    (h : Levels L Om) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β)
    (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν) (h0 : x₀ ∈ act Om 0) (hn : 0 < n₀)
    (hw : ∃ ω, InsF F Om x₀ M₁ 0 w₀ ω n₀) (i : ℕ) :
    |B.dq Om V0 x₀ θ Cp n₀ ν w₀ i| ≤ 2 ^ 16 * Nq L Om x₀ θ Cp n₀ i := by
  have hN := Nq_pos (L := L) (Om := Om) (x₀ := x₀) hp hn i
  rw [dq]; split_ifs with h1
  · obtain ⟨ω, hω⟩ := Wq_inv (V0 := V0) hB hE hE' hR h hs hp h0 hn hw i
    have h2 := (yv_act_iff h h0 i).1 (yv_up (i := i + 1) h h0 h1).2
    have hT : 0 < ν / Nq L Om x₀ θ Cp n₀ i := div_pos hp.ν_pos hN
    have hTN : ν / Nq L Om x₀ θ Cp n₀ i * Nq L Om x₀ θ Cp n₀ i = ν := div_mul_cancel₀ _ hN.ne'
    exact (step_contract (V0 := V0) hB hE hE' hR h hs hp.β_nonneg h0 hT hp.τ_pos hω h2
        (by rw [hTN]; exact hp.hD) hp.hDβ).2
  · rw [abs_zero]; positivity

/-! ### 精确公式 -/

variable (B Om V0) in
/-- 带插入 `𝒪` 的逐层积分。 -/
noncomputable def ZO (𝒪 : 𝔽 → ℝ) : ℕ → 𝔽 → ℝ
  | 0, φ => 𝒪 φ * ∏ x ∈ act Om 0, Real.exp (-V0 x φ)
  | i + 1, φ => ∫ ω, ZO 𝒪 i ((B.N i).fs (B.cells Om i) ω + φ) ∂(B.N i).P

variable (B) in
/-- 初始的插入：`𝒪 e^{-V(S)}` 放在聚合物 `S` 上。 -/
noncomputable def w₀O (𝒪 : 𝔽 → ℝ) (S : Finset Blk) (X : Finset Blk) (φ : 𝔽) : ℝ :=
  if X = S then 𝒪 φ * ∏ x ∈ S, Real.exp (-B.V x φ) else 0

/-- **带插入的配分函数。** -/
theorem ZO_eq (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hE' : B.EstT lam K₀) (hR : 2 < R)
    (h : Levels L Om) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β)
    (hp : SmallIns L R lam K₀ M₁ β θ Cp τ ν) (h0 : x₀ ∈ act Om 0) (hn : 0 < n₀)
    (hV0 : ∀ x, F.Nice {x} (V0 x)) (hV00 : ∀ x ∈ mg L Om 0, V0 x = B.V x)
    {𝒪 : 𝔽 → ℝ} {S : Finset Blk} (hS : S ⊆ mg L Om 0) (hxS : x₀ ∈ S)
    (hw : ∃ ω, InsF F Om x₀ M₁ 0 (B.w₀O 𝒪 S) ω n₀) : ∀ (i : ℕ) (φ : 𝔽),
      B.ZO Om V0 𝒪 i φ = Real.exp (-B.EΩ Om i) *
        ((∑ j ∈ range i, B.dq Om V0 x₀ θ Cp n₀ ν (B.w₀O 𝒪 S) j) * B.ZZ Om V0 i φ +
          B.InsZ Om V0 x₀ i (B.Wq Om V0 x₀ θ Cp n₀ ν (B.w₀O 𝒪 S) i) φ) := by
  have hκ := hs.s156.κ_nonneg
  have hcP := hs.s156.p_nonneg
  have hrefl : ∀ x, Tch L x x := tch_refl h.odd.pos
  have hSt : S ⊆ tl L Om 0 := fun x hx => mem_tl.2 (Or.inr (mg_act (hS hx)))
  intro i
  induction i with
  | zero =>
    intro φ
    have h1 : B.InsZ Om V0 x₀ 0 (B.w₀O 𝒪 S) φ = 𝒪 φ * ∏ x ∈ act Om 0, Real.exp (-V0 x φ) := by
      have hSm : S ∈ (polys (tl L Om 0)).filter (fun X => yv L Om x₀ 0 ∈ X) :=
        mem_filter.2 ⟨mem_polys.2 ⟨hSt, ⟨x₀, hxS⟩⟩, hxS⟩
      rw [InsZ_eq h h0, sum_eq_single_of_mem S hSm fun X _ hne => by rw [w₀O, if_neg hne, zero_mul]]
      rw [w₀O, if_pos rfl, mul_assoc]
      congr 1
      have h2 : gOut (Tch L) (tl L Om 0) (fun x => Real.exp (-B.Vv V0 x φ))
          (fun Y => B.Kv Om V0 0 Y φ) S = ∏ x ∈ act Om 0 \ S, Real.exp (-V0 x φ) := by
        rw [gOut, sum_eq_single_of_mem ∅]
        · rw [prod_empty, mul_one, U, biUnion_empty, union_empty, tl_zero]
          refine prod_congr rfl fun x hx => ?_
          rw [Vv, if_pos (mem_act.1 (Finset.mem_sdiff.1 hx).1).1]
        · exact mem_filter.2 ⟨mem_fams.2 ⟨fun Y hY => absurd hY (notMem_empty _), fun Y hY =>
            absurd hY (notMem_empty _), fun Y hY => absurd hY (notMem_empty _)⟩,
            fun Y hY => absurd hY (notMem_empty _)⟩
        · intro 𝒴 _ hne
          obtain ⟨Y, hY⟩ := nonempty_iff_ne_empty.2 hne
          rw [prod_eq_zero hY rfl, mul_zero]
      have h3 : ∏ x ∈ S, Real.exp (-B.V x φ) = ∏ x ∈ S, Real.exp (-V0 x φ) :=
        prod_congr rfl fun x hx => by rw [hV00 x (hS hx)]
      rw [h2, h3, mul_comm]
      exact prod_sdiff (tl_zero (L := L) (Om := Om) ▸ hSt)
    rw [ZO, Wq, h1, EΩ]; simp
  | succ i ih =>
    intro φ
    obtain ⟨ω, hω⟩ := Wq_inv (V0 := V0) hB hE hE' hR h hs hp h0 hn hw i
    have hN := Nq_pos (L := L) (Om := Om) (x₀ := x₀) hp hn i
    have hT : 0 < ν / Nq L Om x₀ θ Cp n₀ i := div_pos hp.ν_pos hN
    rw [ZO]
    simp only [ih]
    rw [integral_const_mul, integral_add ((ZZ_int hB hE hκ hcP hR h hV0 hV00 i φ).const_mul _)
      (InsZ_int hB hE hκ hcP hR h hV0 hV00 hω φ), integral_const_mul,
      one_step hB hE hκ hcP hR h hV0 hV00 i φ, ins_plain hB hE hκ hcP hR h h0 hV0 hV00 hT hω φ]
    have hE1 : Real.exp (-B.EΩ Om (i + 1)) = Real.exp (-B.EΩ Om i) * B.cE Om i := by
      rw [cE, ← Real.exp_sum, ← Real.exp_add, EΩ, EΩ, sum_range_succ]
      congr 1; ring
    rw [hE1, sum_range_succ, dq, Wq]
    split_ifs with h1
    · have h2 := (yv_act_iff h h0 i).1 (yv_up (i := i + 1) h h0 h1).2
      rw [ins_extract h h0 h2]; ring
    · ring

end Bulk

end

end Flow

end ConformalPhi4
