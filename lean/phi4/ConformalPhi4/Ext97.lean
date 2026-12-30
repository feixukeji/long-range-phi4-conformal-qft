/-
**引理 9.7(b)**（`h` 范数）：以锚块为中心的偶的插入，提取 `1, φ², φ∂φ, φ⁴` 之后主项的收缩。

设锚块 `y = y_i` 是新块 `l = up y` 的中心子块，插入 `w` 是偶的，则
  `𝓛⁰w(Z) = 1_{Z = {l}} · (∑_{X 小} p_X) · e^{-Ṽ(l)} / e^{E₀(l)} + 𝓑w(Z)`，
`p_X = c₀ + c₂ e² + ∑_μ c_{2μ} e d_μ + c₄ e⁴`（`e`、`d_μ` 是场在中心的值与一阶导数），系数以常数乘 `ω(X)` 为界，
  `‖𝓑w‖ ≤ (θ_w + C₉₇ K₆ λ²δ²) ‖w‖`，`λ = L^{-Δ}`，`δ = K/L`，即 `λ²δ² = K² L^{-(7-ε)/2}`；
`C₉₇` 是绝对常数，`K₆` 与 `L`、`ε` 无关，`θ_w = (e⁴ 2^{D(L)})^{217}/M₁` 在 `M₁` 大时任意小。
-/
import ConformalPhi4.Ext6
import ConformalPhi4.InsContract

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L}

/-! ### 涨落场的对称性 -/

namespace Noise

variable {i : ℕ} (N : Noise F i)

/-- 胞腔之和的分布是对称的。 -/
lemma fs_symm (S : Finset N.C) : N.P.map (fun ω => -N.fs S ω) = N.P.map (N.fs S) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : (fun ω => -N.fs ∅ ω) = N.fs ∅ := by funext ω; simp [fs]
    rw [h]
  | insert c S hc ih =>
    have hins : N.fs (insert c S) = fun ω => N.fs S ω + N.ζ c ω := by
      funext ω; rw [fs, sum_insert hc, add_comm]; rfl
    have hind : IndepFun (N.fs S) (N.ζ c) N.P := by
      have h1 := N.indep.indepFun_finsetSum_of_notMem N.meas hc
      have h2 : (∑ j ∈ S, N.ζ j) = N.fs S := by funext ω; rw [fs, Finset.sum_apply]
      rwa [h2] at h1
    have mW := N.fs_meas S
    have mY := N.meas c
    have mW' : Measurable fun ω => -N.fs S ω := mW.neg
    have mY' : Measurable fun ω => -N.ζ c ω := mY.neg
    have hind' : IndepFun (fun ω => -N.fs S ω) (fun ω => -N.ζ c ω) N.P :=
      hind.comp measurable_neg measurable_neg
    have hlaw : N.P.map (fun ω => (-N.fs S ω, -N.ζ c ω)) = N.P.map fun ω => (N.fs S ω, N.ζ c ω) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map mW.aemeasurable mY.aemeasurable).1 hind,
        (indepFun_iff_map_prod_eq_prod_map_map mW'.aemeasurable mY'.aemeasurable).1 hind',
        ih, N.symm c]
    have hadd : Measurable fun r : 𝔽 × 𝔽 => r.1 + r.2 := measurable_fst.add measurable_snd
    have h1 := congrArg (Measure.map fun r : 𝔽 × 𝔽 => r.1 + r.2) hlaw
    rw [Measure.map_map hadd (mW'.prodMk mY'), Measure.map_map hadd (mW.prodMk mY)] at h1
    rw [hins]
    have h2 : (fun ω => -(N.fs S ω + N.ζ c ω)) =
        (fun r : 𝔽 × 𝔽 => r.1 + r.2) ∘ fun ω => (-N.fs S ω, -N.ζ c ω) := by
      funext ω; simp only [Function.comp_apply]; abel
    rw [h2]; exact h1

/-- 偶的活动度积分后仍是偶的。 -/
lemma kS_even {S : Finset N.C} {a : 𝔽 → ℝ} (hm : Measurable a) (ha : ∀ φ, a (-φ) = a φ) (φ : 𝔽) :
    kS N S a (-φ) = kS N S a φ := by
  have mW := N.fs_meas S
  have mW' : Measurable fun ω => -N.fs S ω := mW.neg
  have hg : Measurable fun ψ : 𝔽 => a (ψ + φ) := hm.comp (measurable_add_const φ)
  have h1 : ∀ ω, a (N.fs S ω + -φ) = a (-N.fs S ω + φ) := fun ω => by
    rw [← ha]; congr 1; abel
  rw [kS, kS]
  simp only [h1]
  rw [← integral_map (φ := fun ω => -N.fs S ω) mW'.aemeasurable (f := fun ψ => a (ψ + φ))
    hg.aestronglyMeasurable, fs_symm, integral_map mW.aemeasurable hg.aestronglyMeasurable]

end Noise

/-! ### 标架的标度 -/

/-- 标架在 `X` 上的标度条件：`e f`、`d f`、余项分别带因子 `λ`、`λδ`、`λδ²`。 -/
structure Frame.Sc {y : Blk} (Fr : Frame F y) (X : Finset Blk) (l : Blk) (lam δ : ℝ) : Prop where
  one_le : ∀ x ∈ X, F.p x Fr.one ≤ 1
  ξ_le : ∀ x ∈ X, ∀ ν, F.p x (Fr.ξ ν) ≤ 15
  e_sc : ∀ f, |Fr.e f| ≤ lam * F.p l f
  d_sc : ∀ x ∈ X, ∀ f, F.p x (∑ ν, Fr.d ν f • Fr.ξ ν) ≤ lam * δ * F.p l f
  r_sc : ∀ x ∈ X, ∀ f, F.p x (f - (Fr.e f • Fr.one + ∑ ν, Fr.d ν f • Fr.ξ ν)) ≤ lam * δ ^ 2 * F.p l f

lemma Frame.Sc.dec {y : Blk} {Fr : Frame F y} {X : Finset Blk} {l : Blk} {lam δ N : ℝ}
    (h : Fr.Sc X l lam δ) (hl : 0 ≤ lam) (hδ : 0 ≤ δ) {f : 𝔽} (hf : F.p l f ≤ N) :
    Dec F X Fr.one Fr.ξ lam δ N f :=
  ⟨Fr.e f, fun ν => Fr.d ν f, f - (Fr.e f • Fr.one + ∑ ν, Fr.d ν f • Fr.ξ ν), by abel,
    (h.e_sc f).trans (mul_le_mul_of_nonneg_left hf hl),
    fun x hx => (h.d_sc x hx f).trans (mul_le_mul_of_nonneg_left hf (by positivity)),
    fun x hx => (h.r_sc x hx f).trans (mul_le_mul_of_nonneg_left hf (by positivity))⟩

/-! ### 几何 -/

/-- 以中心子块为锚的小集在一个新块之内。 -/
lemma up_mid (hodd : Odd L) (hL : 180 ≤ L) {i : ℕ} {X : Finset Blk} {y : Blk}
    (hX : ∀ x ∈ X, x.lev = i) (hc : Conn (Tch L) X) (h8 : X.card ≤ 8) (hyX : y ∈ X)
    (hmid : ∀ k, y.pos k = L * (up (L := L) y).pos k) {x : Blk} (hx : x ∈ X) :
    up (L := L) x = up (L := L) y := by
  refine Blk.ext (by simp [up, hX x hx, hX y hyX]) (funext fun k => ?_)
  have h1 := small_near hodd.pos hc h8 hX hyX hx k
  have h2 := hmid k
  have h3 := par_bound hodd (x.pos k)
  change (x.pos k + (L : ℤ) / 2) / L = (up (L := L) y).pos k
  set a := (up (L := L) y).pos k
  set b := (x.pos k + (L : ℤ) / 2) / L
  have hLz : (180 : ℤ) ≤ L := by exact_mod_cast hL
  have h4 : |(L : ℤ) * (b - a)| < L := by
    have e : (L : ℤ) * (b - a) = -(x.pos k - L * b) + (x.pos k - y.pos k) := by rw [h2]; ring
    rw [e]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_neg]; omega
  rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < L)] at h4
  have h5 : |b - a| < 1 := by
    by_contra h6
    push Not at h6
    have := mul_le_mul_of_nonneg_left h6 (by omega : (0 : ℤ) ≤ L)
    linarith
  have := Int.abs_lt_one_iff.1 h5
  omega

/-- 引理 9.7(b) 的附加前提：势是偶的；B3 用于新块去掉小集，并带多项式权。`K₆` 与 `L`、`ε` 无关。 -/
structure Bulk.Est6 (B : Bulk F) (K₆ : ℝ) : Prop where
  K₆_nonneg : 0 ≤ K₆
  even : ∀ x φ, B.Vt x (-φ) = B.Vt x φ
  B23 : ∀ l : Blk, 1 ≤ l.lev → ∀ W ⊆ kids L {l}, W.card ≤ 8 → ∀ φ f, F.p l f ≤ 1 →
    J (fun s : ℝ => ((Real.exp (-∑ x ∈ kids L {l} \ W, B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 *
      (1 + F.p l φ) ^ 10 ≤ K₆ * Real.exp (F.Q l φ / 2)

namespace Bulk

variable (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ) (x₀ : Blk)

/-- `e^{-Ṽ(X)}`。 -/
noncomputable def eVt (X : Finset Blk) (φ : 𝔽) : ℝ := ∏ x ∈ X, Real.exp (-B.Vt x φ)

/-- 从 `w(X)` 提出的多项式 `p_X`。 -/
noncomputable def pX {y : Blk} (Fr : Frame F y) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (X : Finset Blk) : 𝔽 → ℝ :=
  Fr.pol (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X)

/-- 主项的收缩部分。 -/
noncomputable def GX6 {y : Blk} (Fr : Frame F y) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (l : Blk) (X : Finset Blk)
    (φ : 𝔽) : ℝ :=
  (Real.exp (B.E0 l))⁻¹ * (Fr.J6 (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X) φ *
    Real.exp (-∑ x ∈ kids L {l} \ X, B.Vt x φ))

/-- 主项的相关部分：`(∑_X p_X) e^{-Ṽ(l) - E₀(l)}`，支在一个新块 `l` 上。 -/
noncomputable def relP {y : Blk} (Fr : Frame F y) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  if Z = {up (L := L) y} then (∑ X ∈ Sg L Om x₀ i, B.pX Om Fr i w X φ) *
    ((Real.exp (B.E0 (up (L := L) y)))⁻¹ * Real.exp (-∑ x ∈ kids L {up (L := L) y}, B.Vt x φ)) else 0

/-- 主项的不相关部分 `𝓑w`。 -/
noncomputable def Brest {y : Blk} (Fr : Frame F y) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  B.LL0 Om V0 x₀ i w Z φ - B.relP Om x₀ Fr i w Z φ

variable {B Om V0 x₀} {κ₀ cP R lam K₀ K₆ δ A M₁ n : ℝ} {i : ℕ} {w : Finset Blk → 𝔽 → ℝ}
  {X : Finset Blk} {y : Blk} {Fr : Frame F y}

lemma eVt_nice (X : Finset Blk) : F.Nice X (B.eVt X) := Nice.prod _ fun x hx =>
  (B.nice_Vt x).neg.exp.mono (singleton_subset_iff.2 hx)

lemma eVt_even (h6 : B.Est6 K₆) (X : Finset Blk) (φ : 𝔽) : B.eVt X (-φ) = B.eVt X φ :=
  prod_congr rfl fun x _ => by rw [h6.even]

lemma eVt_bd (hE : B.Est κ₀ cP R) (h8 : X.card ≤ 8) {φ f : 𝔽} (hf : ∀ x ∈ X, F.p x f ≤ 1) :
    J (fun s : ℝ => ((B.eVt X (φ + s • f) : ℝ) : ℂ)) 0 ≤ 2 ^ 8 := by
  have h6 : ∀ x ∈ X, D2at (fun s : ℝ => ((Real.exp (-B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 :=
    fun x _ => (B.nice_Vt x).neg.exp.d2 φ f 0
  simp only [eVt, Complex.ofReal_prod]
  refine (J_prod_le X h6).trans ((prod_le_prod (fun _ _ => J_nonneg _ _) fun x hx =>
    hE.B3 x φ f (hf x hx)).trans ?_)
  rw [prod_const]; exact pow_le_pow_right₀ (by norm_num) h8

lemma eVt_zero (hT : B.EstT lam K₀) (h8 : X.card ≤ 8) : 0 < B.eVt X 0 ∧ (B.eVt X 0)⁻¹ ≤ 2 ^ 8 := by
  refine ⟨prod_pos fun _ _ => Real.exp_pos _, ?_⟩
  rw [eVt, ← prod_inv_distrib]
  calc _ ≤ ∏ _x ∈ X, (2 : ℝ) := prod_le_prod (fun _ _ => (inv_pos.2 (Real.exp_pos _)).le) fun x _ => by
        rw [← Real.exp_neg, neg_neg]
        calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 ((abs_le.1 (hT.Vt0 x)).2)
          _ = 2 := exp_log2
    _ = 2 ^ X.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) h8

lemma kS_half1 (hT : B.EstT lam K₀) {l : Blk} (hX : X ⊆ mg L Om i) (hXl : X.image (up (L := L)) = {l})
    (h8 : X.card ≤ 8) (hw : F.Bd X (w X) A) (hA : 0 ≤ A) {φ f : 𝔽} (hf : ∀ x ∈ X, F.p x f ≤ 1) :
    J (fun s : ℝ => ((kS (B.N i) (B.cells Om i) (w X) (φ + s • f) : ℝ) : ℂ)) 0 ≤
      2 ^ 8 * A * Real.exp (F.Q l φ / 2) := by
  have h1 := (kS_half hT hX hw hA).2 φ f hf
  rw [hXl, sum_singleton] at h1
  have h2 : (2 : ℝ) ^ X.card ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) h8
  calc _ ≤ _ := h1
    _ ≤ A * (2 ^ 8 * Real.exp (F.Q l φ / 2)) := by gcongr
    _ = _ := by ring

/-- `p_X` 的系数的界。 -/
theorem pX_coef (hE : B.Est κ₀ cP R) (hT : B.EstT lam K₀) {l : Blk} (hX : X ⊆ mg L Om i)
    (hXl : X.image (up (L := L)) = {l}) (h8 : X.card ≤ 8) (hS : Fr.Sc X l lam δ) (hw : F.Bd X (w X) A)
    (hA : 0 ≤ A) :
    |Frame.c₀ (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X)| ≤ 2 ^ 16 * A ∧
      |Fr.c₂ (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X)| ≤ 2 ^ 33 * A ∧
      (∀ ν, |Fr.cx (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X) ν| ≤ 2 ^ 41 * A) ∧
      |Fr.c₄ (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X)| ≤ 2 ^ 50 * A := by
  obtain ⟨z0, z1⟩ := eVt_zero hT h8
  obtain ⟨h1, h2, h3, h4⟩ := Frame.coef_bd (Fr := Fr) (B := 2 ^ 8 * A) (kS_half hT hX hw hA).1
    (eVt_nice (B := B) X) (by positivity) (fun f hf => by
      have h5 := kS_half1 (φ := 0) hT hX hXl h8 hw hA hf
      simpa only [zero_add, hT.Q0, zero_div, Real.exp_zero, mul_one] using h5) (fun f hf => by
      simpa only [zero_add] using eVt_bd (φ := 0) hE h8 hf) z0 z1 hS.one_le hS.ξ_le
  exact ⟨h1.trans (le_of_eq (by ring)), h2.trans (le_of_eq (by ring)),
    fun ν => (h3 ν).trans (le_of_eq (by ring)), h4.trans (le_of_eq (by ring))⟩

/-- 好的主项的分解。 -/
lemma tX_good6 (h : Levels L Om) {l : Blk} (hX : X ⊆ mg L Om i) (hXl : X.image (up (L := L)) = {l}) (φ : 𝔽) :
    B.tX Om V0 i w X {l} φ = B.pX Om Fr i w X φ *
      ((Real.exp (B.E0 l))⁻¹ * Real.exp (-∑ x ∈ kids L {l}, B.Vt x φ)) + B.GX6 Om Fr i w l X φ := by
  have hZa : ({l} : Finset Blk) ⊆ act Om (i + 1) := hXl ▸ up_act h i hX
  have hZl : ∀ l' ∈ ({l} : Finset Blk), l'.lev = i + 1 := fun l' hl => (mem_act.1 (hZa hl)).1
  obtain ⟨hu, hkm⟩ := units_eq h i hZa
  have hXk : X ⊆ kids L {l} := fun x hx => (mem_kids h.odd hZl).2 (hXl ▸ mem_image_of_mem _ hx)
  have h1 : ∏ l' ∈ ({l} : Finset Blk), B.cst ((mg L Om i).image (cls L Om i)) l' = Real.exp (B.E0 l) := by
    rw [prod_singleton, cst, if_pos (by rw [image_mg h i]; exact hZa (mem_singleton_self l))]
  have h2 : wt (vS (mg L Om i) B.Vt (B.Vv V0) φ) (kids L {l} \ X) =
      Real.exp (-∑ x ∈ kids L {l} \ X, B.Vt x φ) := by
    rw [wt, ← sum_neg_distrib, Real.exp_sum]
    exact prod_congr rfl fun x hx => by rw [vS, if_pos (hkm (Finset.mem_sdiff.1 hx).1)]
  have h3 : Real.exp (-∑ x ∈ kids L {l}, B.Vt x φ) = B.eVt X φ *
      Real.exp (-∑ x ∈ kids L {l} \ X, B.Vt x φ) := by
    rw [eVt, ← Real.exp_sum, ← Real.exp_add, ← sum_sdiff hXk, sum_neg_distrib]
    congr 1; ring
  have h4 : 𝔼 (B.N i) (KS (B.N i) (B.cells Om i) w φ X) = kS (B.N i) (B.cells Om i) (w X) φ := rfl
  rw [tX, hu, h1, h2, h4, h3, GX6, Frame.J6, pX]; ring

/-- 收缩估计中的绝对常数。 -/
noncomputable def C97 : ℝ := 2 ^ 76 * C6

lemma C97_nonneg : 0 ≤ C97 := by unfold C97 C6; positivity

/-- **单个小集的收缩**，因子 `λ²δ²`。 -/
theorem GX6_bd (h : Levels L Om) (hE : B.Est κ₀ cP R) (hT : B.EstT lam K₀) (h6 : B.Est6 K₆)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hlδ : lam ^ 2 ≤ δ) (hyX : y ∈ X) (hX : X ⊆ mg L Om i)
    (hXl : X.image (up (L := L)) = {up (L := L) y}) (h8 : X.card ≤ 8)
    (hS : Fr.Sc X (up (L := L) y) lam δ) (hw : F.Bd X (w X) A) (hev : ∀ φ, w X (-φ) = w X φ) (hA : 0 ≤ A) :
    F.Bd {up (L := L) y} (B.GX6 Om Fr i w (up (L := L) y) X) (C97 * K₆ * (lam ^ 2 * δ ^ 2) * A) := by
  set l := up (L := L) y with hl
  have hZa : ({l} : Finset Blk) ⊆ act Om (i + 1) := hXl ▸ up_act h i hX
  have hZl : ∀ l' ∈ ({l} : Finset Blk), l'.lev = i + 1 := fun l' hl => (mem_act.1 (hZa hl)).1
  have hXk : X ⊆ kids L {l} := fun x hx => (mem_kids h.odd hZl).2 (hXl ▸ mem_image_of_mem _ hx)
  have hb := (kS_half hT hX hw hA).1
  have hW := eVt_nice (B := B) X
  have nJ := Frame.nice_J6 (Fr := Fr) hyX hb hW
  have hup : ∀ {a : 𝔽 → ℝ} {Y : Finset Blk}, Y ⊆ kids L {l} → F.Nice Y a → F.Nice {l} a := by
    intro a Y hY ha
    refine ⟨fun φ ψ hφ => ha.loc φ ψ fun x hx => ?_, ha.meas, ha.sm⟩
    exact le_antisymm ((F.p_up x _).trans (hφ _ ((mem_kids h.odd hZl).1 (hY hx))).le)
      (apply_nonneg _ _)
  have n2 : F.Nice {l} fun φ => Real.exp (-∑ x ∈ kids L {l} \ X, B.Vt x φ) :=
    hup sdiff_subset (Nice.sum _ fun x hx => (B.nice_Vt x).mono (singleton_subset_iff.2 hx)).neg.exp
  refine ⟨(nice_const _ _).mul ((hup hXk nJ).mul n2), fun φ f hf => ?_⟩
  have hf1 : F.p l f ≤ 1 := hf l (mem_singleton_self l)
  obtain ⟨z0, z1⟩ := eVt_zero hT h8
  have hq1 : ∀ φ, 1 ≤ Real.exp (F.Q l φ / 2) := fun φ =>
    Real.one_le_exp (by have := F.Q_nonneg l φ; positivity)
  have hJ6 : ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) → J (fun s : ℝ =>
      ((Fr.J6 (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X) (φ + s • f) : ℝ) : ℂ)) 0 ≤
        2 ^ 68 * A * ((1 + F.p y φ) ^ 4 * Real.exp (F.Q l φ / 2)) := fun φ f hf => by
    refine (Frame.J6_bd (Fr := Fr) hyX hb hW (B := 2 ^ 8 * A) (by positivity)
      (q := fun φ => Real.exp (F.Q l φ / 2)) hq1 (by simp only [hT.Q0, zero_div, Real.exp_zero])
      (fun φ f hf => kS_half1 hT hX hXl h8 hw hA hf) (fun φ f hf => eVt_bd hE h8 hf) z0 z1
      hS.one_le hS.ξ_le hf).trans (le_of_eq (by ring))
  have hP : 0 ≤ F.p l φ := apply_nonneg _ _
  have hlam := hT.lam_pos
  have hT6 := taylor6 nJ (Frame.J6_even (Fr := Fr) ((B.N i).kS_even hw.1.meas hev) (eVt_even h6 X)) (A := 2 ^ 68 * A)
    (g := fun φ => (1 + F.p y φ) ^ 4 * Real.exp (F.Q l φ / 2)) (by positivity)
    (fun φ => by have : 0 ≤ F.p y φ := apply_nonneg _ _; positivity)
    (fun t ht0 ht1 φ => by
      have h0 : 0 ≤ F.p y φ := apply_nonneg _ _
      have h1 := (F.Q_cvx l).2 (Set.mem_univ φ) (Set.mem_univ (0 : 𝔽)) ht0 (by linarith : 0 ≤ 1 - t)
        (by ring)
      rw [smul_zero, add_zero, hT.Q0, smul_zero, add_zero, smul_eq_mul] at h1
      have h3 : t * F.Q l φ ≤ F.Q l φ := mul_le_of_le_one_left (F.Q_nonneg l φ) ht1
      have h4 : F.p y (t • φ) ≤ F.p y φ := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg ht0]; exact mul_le_of_le_one_left h0 ht1
      have h5 : 0 ≤ F.p y (t • φ) := apply_nonneg _ _
      refine mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 4)
        (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)) hJ6 hS.one_le
    (Frame.J6_nrm hyX hb hW z0.ne') hlam hδ hδ1 hlδ hP
    (hS.dec hlam.le hδ.le le_rfl) (hS.dec hlam.le hδ.le hf1)
  have hT2 := h6.B23 l (by rw [hZl l (mem_singleton_self l)]; omega) X hXk h8 φ f hf1
  set e := Real.exp (F.Q l φ / 2) with he
  have he2 : e * e = ∏ l' ∈ ({l} : Finset Blk), F.G l' φ := by
    rw [prod_singleton, he, ← Real.exp_add, G]; congr 1; ring
  have he0 : 0 < e := Real.exp_pos _
  set J₂ := J (fun s : ℝ => ((Real.exp (-∑ x ∈ kids L {l} \ X, B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 with hJ₂
  have hJ20 : 0 ≤ J₂ := J_nonneg _ _
  have c0 : 0 < (Real.exp (B.E0 l))⁻¹ := inv_pos.2 (Real.exp_pos _)
  have c1 : (Real.exp (B.E0 l))⁻¹ ≤ 2 ^ 8 := by
    have := (prod_E0_inv hE (Z := {l}) (by simp)).2
    rwa [prod_singleton] at this
  have h1 := J_mul_le (nJ.d2 φ f 0) (n2.d2 φ f 0)
  have h2 := J_smul_le (((Real.exp (B.E0 l))⁻¹ : ℝ) : ℂ) ((nJ.d2 φ f 0).mul (n2.d2 φ f 0))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0] at h2
  have hpy : F.p y φ ≤ F.p l φ := F.p_up y φ
  have hpy0 : 0 ≤ F.p y φ := apply_nonneg _ _
  have hC6 : 0 ≤ C6 := by unfold C6; positivity
  have hT3 : J (fun s : ℝ => ((Fr.J6 (kS (B.N i) (B.cells Om i) (w X)) (B.eVt X) (φ + s • f) : ℝ) : ℂ)) 0 ≤
      C6 * (lam ^ 2 * δ ^ 2) * (2 ^ 68 * A * e) * (1 + F.p l φ) ^ 10 := by
    refine hT6.trans ?_
    have h4 : (1 + F.p y φ) ^ 4 ≤ (1 + F.p l φ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    calc _ ≤ C6 * (lam ^ 2 * δ ^ 2) * (1 + F.p l φ) ^ 6 * (2 ^ 68 * A * ((1 + F.p l φ) ^ 4 * e)) := by
          gcongr
      _ = _ := by ring
  simp only [GX6, Complex.ofReal_mul]
  calc _ ≤ _ := h2
    _ ≤ 2 ^ 8 * ((C6 * (lam ^ 2 * δ ^ 2) * (2 ^ 68 * A * e) * (1 + F.p l φ) ^ 10) * J₂) :=
        mul_le_mul c1 (h1.trans (mul_le_mul_of_nonneg_right hT3 hJ20)) (J_nonneg _ _) (by norm_num)
    _ = 2 ^ 76 * C6 * (lam ^ 2 * δ ^ 2) * A * e * (J₂ * (1 + F.p l φ) ^ 10) := by ring
    _ ≤ 2 ^ 76 * C6 * (lam ^ 2 * δ ^ 2) * A * e * (K₆ * e) := mul_le_mul_of_nonneg_left hT2 (by positivity)
    _ = _ := by rw [← he2, C97]; ring

end Bulk

end

end Flow

end ConformalPhi4
