/-
引理 14.2(b)：成对的权 `H` 对涨落场的积分。

`ζ₀ = ζ`、`ζ₁ = ρ_k * ζ`（引理 14.1(d) 的耦合），`p_x(ζ₁ - ζ₀) ≤ δ s_x`，`s_x` 由 Sobolev 不等式
（`σ ≥ 6`）受相邻块上 `ζ₀` 的调节子的指数控制。由附录 B 的 B1（到 `10κ` 为止）得到
`∫ ∏_{x ∈ O} H_x ≤ CH^{|O|} ∏ G`，`CH = 2^{10}` 是绝对常数。
-/
import ConformalPhi4.PairQ

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster

lemma exp3 (u v w a b c : ℝ) : Real.exp (u + v + w) ≤ Real.exp (a / 2 + b / 4 + c / 4) *
    (1 / 2 * Real.exp (2 * u - a) + 1 / 4 * Real.exp (4 * v - b) + 1 / 4 * Real.exp (4 * w - c)) := by
  set m := (2 * u - a) / 2 + (4 * v - b) / 4 + (4 * w - c) / 4 with hm
  have h : ∀ x : ℝ, Real.exp m * (1 + (x - m)) ≤ Real.exp x := fun x => by
    have h1 := Real.add_one_le_exp (x - m)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
    rw [← Real.exp_add, add_sub_cancel] at h2
    linarith
  have h1 := h (2 * u - a)
  have h2 := h (4 * v - b)
  have h3 := h (4 * w - c)
  have h4 : Real.exp m ≤ 1 / 2 * Real.exp (2 * u - a) + 1 / 4 * Real.exp (4 * v - b) + 1 / 4 * Real.exp (4 * w - c) := by
    have h5 : Real.exp m = 1 / 2 * (Real.exp m * (1 + (2 * u - a - m))) + 1 / 4 * (Real.exp m * (1 + (4 * v - b - m))) +
        1 / 4 * (Real.exp m * (1 + (4 * w - c - m))) := by rw [hm]; ring
    linarith
  calc Real.exp (u + v + w) = Real.exp (a / 2 + b / 4 + c / 4) * Real.exp m := by
        rw [← Real.exp_add]; congr 1; rw [hm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

open Classical in
section

/-- 与 `x` 接触的同层块（含 `x`）。 -/
noncomputable def nb1 (x : Blk) : Finset Blk := (box x.pos 1).image (Blk.mk x.lev)

lemma mem_nb1 {x y : Blk} : y ∈ nb1 x ↔ y.lev = x.lev ∧ ∀ k, |x.pos k - y.pos k| ≤ 1 := by
  rw [nb1, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨rfl, fun k => by have := mem_box.1 ha k; rw [abs_sub_comm]; simpa using this⟩
  · rintro ⟨h1, h2⟩
    refine ⟨y.pos, mem_box.2 fun k => by rw [abs_sub_comm]; simpa using h2 k, ?_⟩
    rw [← h1]

lemma card_nb1 (x : Blk) : (nb1 x).card ≤ 27 :=
  card_image_le.trans (by rw [card_box]; norm_num)

lemma nb1_symm {x y : Blk} (h : y ∈ nb1 x) : x ∈ nb1 y := by
  rw [mem_nb1] at h ⊢
  exact ⟨h.1.symm, fun k => by rw [abs_sub_comm]; exact h.2 k⟩

lemma sum_nb1 (O : Finset Blk) {f : Blk → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ x ∈ O, ∑ y ∈ nb1 x, f y ≤ 27 * ∑ y ∈ O.biUnion nb1, f y := by
  have h1 : ∑ x ∈ O, ∑ y ∈ nb1 x, f y = ∑ y ∈ O.biUnion nb1, ∑ x ∈ O.filter (fun x => y ∈ nb1 x), f y := by
    refine sum_comm' fun x y => ?_
    rw [mem_filter, mem_biUnion]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, x, h.1, h.2⟩, fun h => ⟨h.1.1, h.1.2⟩⟩
  rw [h1, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf y)
  have h2 : O.filter (fun x => y ∈ nb1 x) ⊆ nb1 y := fun x hx => nb1_symm (mem_filter.1 hx).2
  exact_mod_cast (card_le_card h2).trans (card_nb1 y)

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ}

/-- 指数的凸性。 -/
lemma exp_cvx {q : 𝔽 → ℝ} (h : ConvexOn ℝ Set.univ q) : ConvexOn ℝ Set.univ fun φ => Real.exp (q φ) :=
  ⟨convex_univ, fun a _ b _ _ _ hs ht hst =>
    (Real.exp_le_exp.2 (h.2 (Set.mem_univ a) (Set.mem_univ b) hs ht hst)).trans
      (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst)⟩

/-- 两组涨落场的前提：附录 B 的 B1（第 `i` 层），与引理 14.1(d) 的耦合加 Sobolev 不等式。 -/
structure CouHyp (F : Fld 𝔽 L) (i : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ζ : Bool → Ω → 𝔽)
    (S δ : ℝ) : Prop where
  ζm : ∀ b, Measurable (ζ b)
  Q0 : ∀ x, F.Q x 0 = 0
  B1 : ∀ b, ∀ m : ℝ, 1 ≤ m → m ≤ 10 → ∀ X : Finset Blk, (∀ x ∈ X, x.lev = i) → ∀ φ,
    Integrable (fun ω => Real.exp (m * F.E X (ζ b ω) φ)) P ∧
      ∫ ω, Real.exp (m * F.E X (ζ b ω) φ) ∂P ≤ 2 ^ X.card * Real.exp (3 * m * ∑ x ∈ X, F.Q x φ)
  up : ∀ X : Finset Blk, (∀ x ∈ X, x.lev = i) → ∀ φ,
    3 * ∑ x ∈ X, F.Q x φ ≤ ∑ l ∈ X.image (up (L := L)), F.Q l φ
  cou : ∀ x : Blk, x.lev = i → ∀ ω, F.p x (ζ true ω - ζ false ω) ^ 2 ≤
    δ ^ 2 * (S * ∑ y ∈ nb1 x, (F.Q y (ζ false ω) + F.A y (ζ false ω)))

variable {F : Fld 𝔽 L} {i : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ζ : Bool → Ω → 𝔽} {S δ : ℝ}

/-- `s_x`。 -/
noncomputable def sx (F : Fld 𝔽 L) (ζ : Bool → Ω → 𝔽) (S : ℝ) (x : Blk) (ω : Ω) : ℝ :=
  Real.sqrt (S * ∑ y ∈ nb1 x, (F.Q y (ζ false ω) + F.A y (ζ false ω)))

lemma sx_nonneg (x : Blk) (ω : Ω) : 0 ≤ sx F ζ S x ω := Real.sqrt_nonneg _

/-- 成对的权。 -/
noncomputable def Hw (F : Fld 𝔽 L) (ζ : Bool → Ω → 𝔽) (S η : ℝ) (e : ℕ) (x : Blk) (ω : Ω) (φ : 𝔽) : ℝ :=
  (F.Gh x (ζ false ω) φ + F.Gh x (ζ true ω) φ) * (1 + η * sx F ζ S x ω) ^ e

lemma Hw_nonneg {η : ℝ} (hη : 0 ≤ η) (e : ℕ) (x : Blk) (ω : Ω) (φ : 𝔽) : 0 ≤ Hw F ζ S η e x ω φ := by
  have h1 := F.one_le_Gh x (ζ false ω) φ
  have h2 := F.one_le_Gh x (ζ true ω) φ
  have h3 := mul_nonneg hη (sx_nonneg (F := F) (ζ := ζ) (S := S) x ω)
  exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)

lemma prod_Hw (η : ℝ) (e : ℕ) (O : Finset Blk) (ω : Ω) (φ : 𝔽) : ∏ x ∈ O, Hw F ζ S η e x ω φ =
    ∑ T ∈ O.powerset, Real.exp (F.E T (ζ false ω) φ) * Real.exp (F.E (O \ T) (ζ true ω) φ) *
      ∏ x ∈ O, (1 + η * sx F ζ S x ω) ^ e := by
  simp only [Hw]
  rw [prod_mul_distrib, prod_add, sum_mul]
  simp only [Fld.prod_Gh]

lemma E_cvx (X : Finset Blk) (w : 𝔽) : ConvexOn ℝ Set.univ fun φ => F.E X w φ := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  simp only [Fld.E, smul_eq_mul, mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h3 := (F.Q_cvx x).2 (Set.mem_univ (w + a)) (Set.mem_univ (w + b)) hs ht hst
  have h4 : s • (w + a) + t • (w + b) = w + (s • a + t • b) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul]
  have h5 := (F.Q_cvx x).2 (Set.mem_univ a) (Set.mem_univ b) hs ht hst
  rw [h4] at h3
  simp only [smul_eq_mul] at h3 h5
  have h6 : F.Q x w + F.A x w = s * (F.Q x w + F.A x w) + t * (F.Q x w + F.A x w) := by
    rw [← add_mul, hst, one_mul]
  linarith

lemma Hw_cvx {η : ℝ} (hη : 0 ≤ η) (e : ℕ) (O : Finset Blk) (ω : Ω) :
    ConvexOn ℝ Set.univ fun φ => ∏ x ∈ O, Hw F ζ S η e x ω φ := by
  have h0 : 0 ≤ ∏ x ∈ O, (1 + η * sx F ζ S x ω) ^ e := prod_nonneg fun x _ =>
    pow_nonneg (by have := mul_nonneg hη (sx_nonneg (F := F) (ζ := ζ) (S := S) x ω); linarith) _
  have h1 : (fun φ => ∏ x ∈ O, Hw F ζ S η e x ω φ) = fun φ => ∑ T ∈ O.powerset,
      (∏ x ∈ O, (1 + η * sx F ζ S x ω) ^ e) • Real.exp (F.E T (ζ false ω) φ + F.E (O \ T) (ζ true ω) φ) := by
    funext φ; rw [prod_Hw]
    exact sum_congr rfl fun T _ => by rw [Real.exp_add, smul_eq_mul]; ring
  rw [h1]
  have h2 : ∀ s : Finset (Finset Blk), ConvexOn ℝ Set.univ fun φ => ∑ T ∈ s,
      (∏ x ∈ O, (1 + η * sx F ζ S x ω) ^ e) • Real.exp (F.E T (ζ false ω) φ + F.E (O \ T) (ζ true ω) φ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | insert T s hT ih =>
      simp only [sum_insert hT]
      exact ((exp_cvx ((E_cvx T _).add (E_cvx (O \ T) _))).smul h0).add ih
  exact h2 _

namespace CouHyp

lemma sx_le (h : CouHyp F i P ζ S δ) (hδ : 0 ≤ δ) (hS : 0 ≤ S) {x : Blk} (hx : x.lev = i) (ω : Ω) :
    F.p x (ζ true ω - ζ false ω) ≤ δ * sx F ζ S x ω := by
  have h1 := h.cou x hx ω
  have h2 : 0 ≤ S * ∑ y ∈ nb1 x, (F.Q y (ζ false ω) + F.A y (ζ false ω)) :=
    mul_nonneg hS (sum_nonneg fun y _ => add_nonneg (F.Q_nonneg _ _) (F.A_nonneg _ _))
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hδ (sx_nonneg x ω)) |>.2
  rw [mul_pow, sx, Real.sq_sqrt h2]; exact h1

/-- 多项式因子的界。 -/
lemma poly_le {η : ℝ} (hη : 0 ≤ η) (hS : 0 ≤ S) (e : ℕ) (he : 108 * (e * η) ^ 2 * S ≤ 1) (O : Finset Blk) (ω : Ω) :
    ∏ x ∈ O, (1 + η * sx F ζ S x ω) ^ e ≤ Real.exp ((O.card + ∑ y ∈ O.biUnion nb1,
      (F.Q y (ζ false ω) + F.A y (ζ false ω))) / 4) := by
  have hf : ∀ y, 0 ≤ F.Q y (ζ false ω) + F.A y (ζ false ω) := fun y => add_nonneg (F.Q_nonneg _ _) (F.A_nonneg _ _)
  have h1 : ∀ x ∈ O, (1 + η * sx F ζ S x ω) ^ e ≤ Real.exp (1 / 4 + (e * η) ^ 2 * (S * ∑ y ∈ nb1 x,
      (F.Q y (ζ false ω) + F.A y (ζ false ω)))) := by
    intro x _
    set s := sx F ζ S x ω with hs
    have hs0 : 0 ≤ s := sx_nonneg x ω
    have hs2 : s ^ 2 = S * ∑ y ∈ nb1 x, (F.Q y (ζ false ω) + F.A y (ζ false ω)) :=
      Real.sq_sqrt (mul_nonneg hS (sum_nonneg fun y _ => hf y))
    have h2 : 1 + η * s ≤ Real.exp (η * s) := by have := Real.add_one_le_exp (η * s); linarith
    refine (pow_le_pow_left₀ (by positivity) h2 e).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [← hs2]
    nlinarith [sq_nonneg (e * η * s - 1 / 2)]
  refine (prod_le_prod (fun x _ => pow_nonneg (by
    have := mul_nonneg hη (sx_nonneg (F := F) (ζ := ζ) (S := S) x ω); linarith) _) h1).trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  have h3 := sum_nb1 O hf
  set Y := ∑ y ∈ O.biUnion nb1, (F.Q y (ζ false ω) + F.A y (ζ false ω)) with hY
  have hY0 : 0 ≤ Y := sum_nonneg fun y _ => hf y
  have h4 : 0 ≤ (e * η) ^ 2 * S := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have h6 := mul_le_mul_of_nonneg_right he hY0
  nlinarith

variable [IsProbabilityMeasure P] [MeasurableAdd 𝔽]

/-- **成对的权的积分。** -/
theorem HI (h : CouHyp F i P ζ S δ) {η : ℝ} (hη : 0 ≤ η) (hS : 0 ≤ S) (e : ℕ) (he : 108 * (e * η) ^ 2 * S ≤ 1)
    (O : Finset Blk) (hO : ∀ x ∈ O, x.lev = i) (φ : 𝔽) :
    Integrable (fun ω => ∏ x ∈ O, Hw F ζ S η e x ω φ) P ∧
      ∫ ω, ∏ x ∈ O, Hw F ζ S η e x ω φ ∂P ≤ (2 ^ 10) ^ O.card * ∏ l ∈ O.image (Tiling.up (L := L)), F.G l φ := by
  set N := O.biUnion nb1 with hN
  have hNl : ∀ y ∈ N, y.lev = i := fun y hy => by
    obtain ⟨x, hx, h1⟩ := mem_biUnion.1 hy
    rw [(mem_nb1.1 h1).1, hO x hx]
  have hNc : (N.card : ℝ) ≤ 27 * O.card := by
    have h1 : N.card ≤ O.card * 27 := card_biUnion_le_card_mul O nb1 27 fun x _ => card_nb1 x
    calc (N.card : ℝ) ≤ ((O.card * 27 : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 27 * O.card := by push_cast; ring
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2n : ∀ n : ℕ, (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := fun n => by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  -- 归一化的积分
  have nrm : ∀ (b : Bool) (m : ℝ), 1 ≤ m → m ≤ 10 → ∀ X : Finset Blk, (∀ x ∈ X, x.lev = i) → ∀ φ,
      Integrable (fun ω => Real.exp (m * F.E X (ζ b ω) φ - (X.card * Real.log 2 + 3 * m * ∑ x ∈ X, F.Q x φ))) P ∧
        ∫ ω, Real.exp (m * F.E X (ζ b ω) φ - (X.card * Real.log 2 + 3 * m * ∑ x ∈ X, F.Q x φ)) ∂P ≤ 1 := by
    intro b m h1 h2 X hX φ
    obtain ⟨h3, h4⟩ := h.B1 b m h1 h2 X hX φ
    simp only [Real.exp_sub]
    refine ⟨h3.div_const _, ?_⟩
    rw [integral_div, div_le_one (Real.exp_pos _), Real.exp_add, ← h2n]
    exact h4
  -- 单项的界
  have term : ∀ T ∈ O.powerset, Integrable (fun ω => Real.exp (F.E T (ζ false ω) φ) *
      Real.exp (F.E (O \ T) (ζ true ω) φ) * ∏ x ∈ O, (1 + η * sx F ζ S x ω) ^ e) P ∧
      ∫ ω, Real.exp (F.E T (ζ false ω) φ) * Real.exp (F.E (O \ T) (ζ true ω) φ) *
        ∏ x ∈ O, (1 + η * sx F ζ S x ω) ^ e ∂P ≤ (2 ^ 9) ^ O.card * ∏ l ∈ O.image (Tiling.up (L := L)), F.G l φ := by
    intro T hT
    have hTO := mem_powerset.1 hT
    obtain ⟨a1, a2⟩ := nrm false 2 (by norm_num) (by norm_num) T (fun x hx => hO x (hTO hx)) φ
    obtain ⟨b1, b2⟩ := nrm true 4 (by norm_num) (by norm_num) (O \ T) (fun x hx => hO x (mem_sdiff.1 hx).1) φ
    obtain ⟨c1, c2⟩ := nrm false 1 le_rfl (by norm_num) N hNl 0
    have hQ0 : ∑ x ∈ N, F.Q x 0 = 0 := sum_eq_zero fun x _ => h.Q0 x
    rw [hQ0, mul_zero, add_zero] at c1 c2
    set a := T.card * Real.log 2 + 3 * 2 * ∑ x ∈ T, F.Q x φ with ha
    set b := (O \ T).card * Real.log 2 + 3 * 4 * ∑ x ∈ O \ T, F.Q x φ with hb
    set M := Real.exp (a / 2 + b / 4 + (O.card + N.card * Real.log 2) / 4) with hM
    set g : Ω → ℝ := fun ω => M * (1 / 2 * Real.exp (2 * F.E T (ζ false ω) φ - a) +
      1 / 4 * Real.exp (4 * F.E (O \ T) (ζ true ω) φ - b) +
      1 / 4 * Real.exp (1 * F.E N (ζ false ω) 0 - N.card * Real.log 2)) with hg
    have hgi : Integrable g P := (((a1.const_mul _).add (b1.const_mul _)).add (c1.const_mul _)).const_mul M
    have hp0 : ∀ ω, 0 ≤ ∏ x ∈ O, (1 + η * sx F ζ S x ω) ^ e := fun ω => prod_nonneg fun x _ =>
      pow_nonneg (by have := mul_nonneg hη (sx_nonneg (F := F) (ζ := ζ) (S := S) x ω); linarith) _
    have hle : ∀ ω, Real.exp (F.E T (ζ false ω) φ) * Real.exp (F.E (O \ T) (ζ true ω) φ) *
        ∏ x ∈ O, (1 + η * sx F ζ S x ω) ^ e ≤ g ω := by
      intro ω
      have h1 := poly_le (F := F) (ζ := ζ) hη hS e he O ω
      set Y := ∑ y ∈ O.biUnion nb1, (F.Q y (ζ false ω) + F.A y (ζ false ω)) with hY
      have h2 : Y ≤ 1 * F.E N (ζ false ω) 0 := by
        rw [one_mul, Fld.E, hY]
        refine sum_le_sum fun y _ => ?_
        have := F.Q_nonneg y (ζ false ω + 0); have := F.Q_nonneg y 0; linarith
      have h3 := exp3 (F.E T (ζ false ω) φ) (F.E (O \ T) (ζ true ω) φ) ((O.card + Y) / 4) a b
        (O.card + N.card * Real.log 2)
      rw [Real.exp_add, Real.exp_add] at h3
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (h3.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h4 : Real.exp (4 * ((O.card + Y) / 4) - (O.card + N.card * Real.log 2)) ≤
          Real.exp (1 * F.E N (ζ false ω) 0 - N.card * Real.log 2) := Real.exp_le_exp.2 (by linarith)
      linarith
    have hmE : ∀ (X : Finset Blk) (b : Bool) (φ : 𝔽), Measurable fun ω => F.E X (ζ b ω) φ := fun X b φ =>
      Finset.measurable_sum _ fun x _ => (((F.Q_meas x).comp ((h.ζm b).add_const φ)).add_const _ |>.add
        ((F.Q_meas x).comp (h.ζm b))).add ((F.A_meas x).comp (h.ζm b))
    have hms : ∀ x, Measurable (sx F ζ S x) := fun x => ((Finset.measurable_sum _ fun y _ =>
      ((F.Q_meas y).comp (h.ζm false)).add ((F.A_meas y).comp (h.ζm false))).const_mul S).sqrt
    have hm : Measurable fun ω => Real.exp (F.E T (ζ false ω) φ) * Real.exp (F.E (O \ T) (ζ true ω) φ) *
        ∏ x ∈ O, (1 + η * sx F ζ S x ω) ^ e :=
      ((hmE _ _ _).exp.mul (hmE _ _ _).exp).mul (Finset.measurable_prod _ fun x _ =>
        (((hms x).const_mul η).const_add 1).pow_const e)
    have hi : Integrable (fun ω => Real.exp (F.E T (ζ false ω) φ) * Real.exp (F.E (O \ T) (ζ true ω) φ) *
        ∏ x ∈ O, (1 + η * sx F ζ S x ω) ^ e) P :=
      hgi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hp0 ω))]; exact hle ω)
    refine ⟨hi, (integral_mono hi hgi hle).trans ?_⟩
    have h5 : ∫ ω, g ω ∂P ≤ M := by
      have e1 : ∫ ω, g ω ∂P = M * (1 / 2 * ∫ ω, Real.exp (2 * F.E T (ζ false ω) φ - a) ∂P +
          1 / 4 * ∫ ω, Real.exp (4 * F.E (O \ T) (ζ true ω) φ - b) ∂P +
          1 / 4 * ∫ ω, Real.exp (1 * F.E N (ζ false ω) 0 - N.card * Real.log 2) ∂P) := by
        simp only [hg]
        have a3 := a1.const_mul (1 / 2 : ℝ)
        have b3 := b1.const_mul (1 / 4 : ℝ)
        have c3 := c1.const_mul (1 / 4 : ℝ)
        have e2 := integral_add (a3.add b3) c3
        have e3 := integral_add a3 b3
        simp only [Pi.add_apply] at e2
        rw [integral_const_mul, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul]
      rw [e1]
      refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
      linarith
    refine h5.trans ?_
    have h6 : ∏ l ∈ O.image (Tiling.up (L := L)), F.G l φ = Real.exp (∑ l ∈ O.image (Tiling.up (L := L)), F.Q l φ) :=
      (Real.exp_sum _ _).symm
    rw [h6, ← pow_mul, h2n, ← Real.exp_add, hM]
    refine Real.exp_le_exp.2 ?_
    have h7 := h.up O hO φ
    have h8 : (T.card : ℝ) + (O \ T).card = O.card := by
      have := card_sdiff_add_card_eq_card hTO
      exact_mod_cast (by omega : T.card + (O \ T).card = O.card)
    have h9 : ∑ x ∈ T, F.Q x φ + ∑ x ∈ O \ T, F.Q x φ = ∑ x ∈ O, F.Q x φ := by
      rw [add_comm]; exact sum_sdiff hTO
    have h10 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h1 := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num); linarith
    have h11 : (0 : ℝ) ≤ (O \ T).card := Nat.cast_nonneg _
    have h12 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    have h13 : (0 : ℝ) ≤ O.card := Nat.cast_nonneg _
    have h14 := mul_le_mul_of_nonneg_right hNc hl2.le
    have h15 := mul_le_mul_of_nonneg_left h10 h13
    have h16 := mul_nonneg h11 hl2.le
    have h17 := mul_nonneg h12 hl2.le
    have h18 : (T.card : ℝ) * Real.log 2 + (O \ T).card * Real.log 2 = O.card * Real.log 2 := by
      rw [← add_mul, h8]
    rw [ha, hb]
    push_cast
    linarith
  simp only [prod_Hw]
  refine ⟨integrable_finsetSum _ fun T hT => (term T hT).1, ?_⟩
  rw [integral_finsetSum _ fun T hT => (term T hT).1]
  refine (sum_le_sum fun T hT => (term T hT).2).trans (le_of_eq ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow]; norm_num

end CouHyp

end

end Flow

end ConformalPhi4
