/-
可变尺度的一步重整化群：数值部分（命题 15.5 证明中 (iv) 与引理 15.6 共用的求和）。

一步由三次归并组成：
  1. 涨落积分与重新分块，对象是活动度 `K(X)` 与 `P(Δ)`，按 `q` 取闭包；
  2. 抽取，对象是 `K̃(Y)` 与 `e^{-F(W)} - 1`；
  3. 边界修正 `e^{-𝖣(Δ)} - 1`（只在可变尺度时出现）。

每次归并都用 `ActBound.sum_gw_nact_le`。冻结的块 `Fz` 不参与接触，所以支在冻结块上的活动度一步之后
不变，也不损失常数。
-/
import ConformalPhi4.ActBound
import ConformalPhi4.Reblock

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Step

open Polymer Cluster Extraction Reblock ActBound

open Classical in
section

variable {ι : Type*}

/-- 一步的几何：`Λ` 是本步的铺砌，`Fz` 是早已冻结的块，`U` 是要并成 `L`-块的块，`Λ ∖ Fz ∖ U` 从此冻结。
`q` 把 `U` 的块映到所在的 `L`-块，其余的块不动。 -/
structure Geom (T : ι → ι → Prop) (q : ι → ι) (Λ Fz U : Finset ι) (D : ℝ) : Prop where
  refl : ∀ x, T x x
  symm : ∀ x y, T x y → T y x
  map : ∀ x y, T x y → T (q x) (q y)
  fz_sub : Fz ⊆ Λ
  u_sub : U ⊆ Λ
  fz_u : Disjoint Fz U
  fix : ∀ x ∈ Λ, x ∉ U → q x = x
  sep : ∀ x ∈ Λ, x ∉ U → x ∉ U.image q
  far : ∀ x ∈ Fz, ∀ n ∈ U.image q, ¬ T x n
  deg_nonneg : 0 ≤ D
  deg : ∀ x ∈ Λ.image q \ Fz, (((Λ.image q \ Fz).filter (T x)).card : ℝ) ≤ D
  fib : ∀ n ∈ U.image q, ((U.filter fun x => q x = n).card : ℝ) ≤ D

variable {T : ι → ι → Prop} {q : ι → ι} {Λ Fz U : Finset ι} {D : ℝ}

/-- 新铺砌中的块，或是新的 `L`-块，或是原来的块。 -/
lemma Geom.mem_image (h : Geom T q Λ Fz U D) {x : ι} (hx : x ∈ Λ.image q) :
    x ∈ U.image q ∨ (x ∈ Λ ∧ x ∉ U) := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  by_cases hyU : y ∈ U
  · exact Or.inl (mem_image_of_mem q hyU)
  · rw [h.fix y hy hyU]; exact Or.inr ⟨hy, hyU⟩

/-- 取闭包后落在不变的块上，则它本来就是这个块。 -/
lemma Geom.eq_of_q (h : Geom T q Λ Fz U D) {x y : ι} (hy : y ∈ Λ) (hx : x ∈ Λ) (hxU : x ∉ U)
    (he : q y = x) : y = x := by
  by_cases hyU : y ∈ U
  · exact absurd (he ▸ mem_image_of_mem q hyU) (h.sep x hx hxU)
  · rw [← he, h.fix y hy hyU]

lemma Geom.fz_image (h : Geom T q Λ Fz U D) : Fz ⊆ Λ.image q := fun x hx => by
  have h1 := h.fix x (h.fz_sub hx) (disjoint_left.1 h.fz_u hx)
  exact Finset.mem_image.2 ⟨x, h.fz_sub hx, h1⟩

lemma Geom.n_fz (h : Geom T q Λ Fz U D) {n : ι} (hn : n ∈ U.image q) : n ∉ Fz := fun hF =>
  h.far n hF n hn (h.refl n)

lemma Geom.n_sub (h : Geom T q Λ Fz U D) : U.image q ⊆ Λ.image q := image_subset_image h.u_sub

/-- 新铺砌中与冻结块接触的块，是原来的不在 `U` 中的块。 -/
lemma Geom.touch_fz (h : Geom T q Λ Fz U D) {x y : ι} (hx : x ∈ Fz) (hy : y ∈ Λ.image q)
    (ht : T x y) : y ∈ Λ ∧ y ∉ U :=
  (h.mem_image hy).resolve_left fun hn => h.far x hx y hn ht

/-- 不动块上取闭包是恒等的几何（第三次归并用）。 -/
lemma Geom.id_step (h : Geom T q Λ Fz U D) (hD : 1 ≤ D) :
    Geom T id (Λ.image q) Fz (U.image q) D where
  refl := h.refl
  symm := h.symm
  map := fun _ _ ht => ht
  fz_sub := h.fz_image
  u_sub := h.n_sub
  fz_u := disjoint_left.2 fun _ hx hn => h.n_fz hn hx
  fix := fun _ _ _ => rfl
  sep := fun x _ hxU => by rwa [image_id]
  far := fun x hx n hn => h.far x hx n (by rwa [image_id] at hn)
  deg_nonneg := h.deg_nonneg
  deg := by rw [image_id]; exact h.deg
  fib := fun n _ => by
    have : (U.image q).filter (fun x => id x = n) ⊆ {n} := fun x hx =>
      mem_singleton.2 (mem_filter.1 hx).2
    calc (((U.image q).filter (fun x => id x = n)).card : ℝ) ≤ (({n} : Finset ι).card : ℝ) := by
          exact_mod_cast card_le_card this
      _ ≤ D := by simpa using hD

/-! ### 三次归并的相容条件与接触 -/

/-- 第一次归并的相容条件：聚合物互不接触，`P` 块在 `U` 中且不在聚合物中。 -/
def V₁ (T : ι → ι → Prop) (U : Finset ι) (𝒞 : Finset (Finset ι ⊕ ι)) : Prop :=
  Ok T 𝒞 ∧ 𝒞.toRight ⊆ U

lemma link₁ (h : Geom T q Λ Fz U D) {𝒞 : Finset (Finset ι ⊕ ι)} (h𝒞 : 𝒞 ⊆ (polys Λ).disjSum Λ)
    (hV : V₁ T U 𝒞) : ∀ a ∈ 𝒞, ∀ b ∈ 𝒞, a ≠ b → tch T (cl q) a b → link T Fz (cl q) a b := by
  -- 每个闭包中的块：或在 `U.image q` 中，或是对象原来的块
  have key : ∀ a ∈ 𝒞, ∀ x ∈ cl q a, x ∈ Λ.image q ∧ (x ∈ Λ → x ∉ U → ∃ X, a = Sum.inl X ∧ x ∈ X) := by
    intro a ha x hx
    rcases mem_disjSum.1 (h𝒞 ha) with ⟨X, hX, rfl⟩ | ⟨i, hi, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have hyΛ := (mem_polys.1 hX).1 hy
      refine ⟨mem_image_of_mem q hyΛ, fun hxΛ hxU => ⟨X, rfl, ?_⟩⟩
      rwa [← h.eq_of_q hyΛ hxΛ hxU rfl]
    · have hx' : x = q i := mem_singleton.1 hx
      have hiU : i ∈ U := hV.2 (mem_toRight.2 ha)
      subst hx'
      exact ⟨mem_image_of_mem q hi, fun hxΛ hxU =>
        absurd (mem_image_of_mem q hiU) (h.sep _ hxΛ hxU)⟩
  -- 一边冻结则矛盾
  have hno : ∀ a ∈ 𝒞, ∀ b ∈ 𝒞, a ≠ b → ∀ x ∈ cl q a, ∀ y ∈ cl q b, T x y → x ∉ Fz := by
    intro a ha b hb hne x hx y hy ht hxF
    obtain ⟨hyΛ, hyU⟩ := h.touch_fz hxF (key b hb y hy).1 ht
    obtain ⟨X, rfl, hxX⟩ := (key a ha x hx).2 (h.fz_sub hxF) (disjoint_left.1 h.fz_u hxF)
    obtain ⟨Y, rfl, hyY⟩ := (key b hb y hy).2 hyΛ hyU
    exact hV.1.1 X (mem_toLeft.2 ha) Y (mem_toLeft.2 hb) (fun he => hne (he ▸ rfl)) x hxX y hyY ht
  rintro a ha b hb hne (rfl | hna)
  · exact absurd rfl hne
  simp only [Apart] at hna
  push Not at hna
  obtain ⟨x, hx, y, hy, ht⟩ := hna
  exact ⟨x, mem_sdiff.2 ⟨hx, hno a ha b hb hne x hx y hy ht⟩, y,
    mem_sdiff.2 ⟨hy, hno b hb a ha hne.symm y hy x hx (h.symm _ _ ht)⟩, ht⟩

/-- 第二次归并（抽取）中的接触。`Sm` 是 `F` 的支集，含于新的 `L`-块。 -/
lemma link₂ (h : Geom T q Λ Fz U D) {Sm : Finset (Finset ι)} (hSm : ∀ W ∈ Sm, W ⊆ U.image q)
    {𝒞 : Finset (Finset ι ⊕ Finset ι)} (h𝒞 : 𝒞 ⊆ (polys (Λ.image q)).disjSum Sm)
    (hV : Valid T 𝒞) : ∀ a ∈ 𝒞, ∀ b ∈ 𝒞, a ≠ b → tch T (Sum.elim id id) a b →
      link T Fz (Sum.elim id id) a b := by
  set s : Finset ι ⊕ Finset ι → Finset ι := Sum.elim id id with hs
  have key : ∀ a ∈ 𝒞, ∀ x ∈ s a, x ∈ Λ.image q ∧ (x ∉ U.image q → ∃ X, a = Sum.inl X ∧ x ∈ X) := by
    intro a ha x hx
    rcases mem_disjSum.1 (h𝒞 ha) with ⟨X, hX, rfl⟩ | ⟨W, hW, rfl⟩
    · exact ⟨(mem_polys.1 hX).1 hx, fun _ => ⟨X, rfl, hx⟩⟩
    · exact ⟨h.n_sub (hSm W hW hx), fun hn => absurd (hSm W hW hx) hn⟩
  have hno : ∀ a ∈ 𝒞, ∀ b ∈ 𝒞, a ≠ b → ∀ x ∈ s a, ∀ y ∈ s b, T x y → x ∉ Fz := by
    intro a ha b hb hne x hx y hy ht hxF
    obtain ⟨hyΛ, hyU⟩ := h.touch_fz hxF (key b hb y hy).1 ht
    obtain ⟨X, rfl, hxX⟩ := (key a ha x hx).2 fun hn => h.n_fz hn hxF
    obtain ⟨Y, rfl, hyY⟩ := (key b hb y hy).2 (h.sep y hyΛ hyU)
    exact hV.1 X (mem_toLeft.2 ha) Y (mem_toLeft.2 hb) (fun he => hne (he ▸ rfl)) x hxX y hyY ht
  rintro a ha b hb hne (rfl | hna)
  · exact absurd rfl hne
  simp only [Apart] at hna
  push Not at hna
  obtain ⟨x, hx, y, hy, ht⟩ := hna
  exact ⟨x, mem_sdiff.2 ⟨hx, hno a ha b hb hne x hx y hy ht⟩, y,
    mem_sdiff.2 ⟨hy, hno b hb a ha hne.symm y hy x hx (h.symm _ _ ht)⟩, ht⟩

/-! ### 数值的一步 -/

/-- 不冻结的块上多乘 `e^t`。 -/
noncomputable def γe (Fz : Finset ι) (γ : ι → ℝ) (t : ℝ) (x : ι) : ℝ :=
  if x ∈ Fz then γ x else γ x * Real.exp t

lemma one_le_γe {γ : ι → ℝ} (hγ : ∀ x, 1 ≤ γ x) {t : ℝ} (ht : 0 ≤ t) (x : ι) :
    1 ≤ γe Fz γ t x := by
  unfold γe
  split_ifs
  · exact hγ x
  · nlinarith [hγ x, Real.one_le_exp ht]

lemma gw_γe (γ : ι → ℝ) (t : ℝ) (Z : Finset ι) :
    gw (γe Fz γ t) Z = gw γ Z * Real.exp (t * (Z \ Fz).card) := by
  have h1 : ∀ x, γe Fz γ t x = γ x * (if x ∈ Fz then 1 else Real.exp t) := fun x => by
    unfold γe; split_ifs <;> simp
  simp only [gw, h1, prod_mul_distrib]
  congr 1
  rw [prod_ite, prod_const_one, one_mul, prod_const, ← Real.exp_nat_mul, mul_comm t]
  have h2 : (Z.filter fun x => x ∉ Fz) = Z \ Fz := by ext x; simp
  rw [h2]

lemma gw_γe_succ (γ : ι → ℝ) (t : ℝ) (Z : Finset ι) :
    gw (γe Fz γ t) Z * Real.exp ((Z \ Fz).card) = gw (γe Fz γ (t + 1)) Z := by
  rw [gw_γe, gw_γe, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- 第一次归并的对象权。 -/
noncomputable def w1 (Fz U : Finset ι) (C p : ℝ) (k : Finset ι → ℝ) : Finset ι ⊕ ι → ℝ :=
  Sum.elim (fun X => C ^ (X \ Fz).card * k X) (fun i => if i ∈ U then C * p else 0)

/-- `𝒮` 的数值界。 -/
noncomputable def s1 (T : ι → ι → Prop) (q : ι → ι) (Λ Fz U : Finset ι) (C p : ℝ)
    (k : Finset ι → ℝ) (Z : Finset ι) : ℝ :=
  nact T (cl q) ((polys Λ).disjSum Λ) (V₁ T U) (w1 Fz U C p k) Z

/-- `e^{-V} (e^F - 1)^+` 的数值界。 -/
noncomputable def jn (T : ι → ι → Prop) (Sm : Finset (Finset ι)) (ρ : ℝ) (Z : Finset ι) : ℝ :=
  nact T id Sm (fun _ => True) (fun _ => ρ) Z

/-- 抽取后的数值界。 -/
noncomputable def s2 (T : ι → ι → Prop) (q : ι → ι) (Λ Fz U : Finset ι) (Sm : Finset (Finset ι))
    (C p ρ : ℝ) (k : Finset ι → ℝ) (Z : Finset ι) : ℝ :=
  nact T (Sum.elim id id) ((polys (Λ.image q)).disjSum Sm) (Valid T)
    (Sum.elim (fun Y => s1 T q Λ Fz U C p k Y + jn T Sm ρ Y) (fun _ => ρ)) Z

/-- 边界修正后的数值界。 -/
noncomputable def s3 (T : ι → ι → Prop) (q : ι → ι) (Λ Fz U : Finset ι) (Sm : Finset (Finset ι))
    (C p ρ : ℝ) (k : Finset ι → ℝ) (Z : Finset ι) : ℝ :=
  nact T (cl id) ((polys (Λ.image q)).disjSum (Λ.image q)) (V₁ T (U.image q))
    (Sum.elim (s2 T q Λ Fz U Sm C p ρ k) (fun l => if l ∈ U.image q then ρ else 0)) Z

/-- 一步之后的数值界；`2` 来自提出真空能。 -/
noncomputable def kNew (T : ι → ι → Prop) (q : ι → ι) (Λ Fz U : Finset ι) (Sm : Finset (Finset ι))
    (C p ρ : ℝ) (k : Finset ι → ℝ) (Z : Finset ι) : ℝ :=
  2 ^ (Z ∩ U.image q).card * s3 T q Λ Fz U Sm C p ρ k Z

lemma sum_disjSum_filter {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (P : α ⊕ β → Prop) [DecidablePred P] [DecidablePred fun a => P (Sum.inl a)]
    [DecidablePred fun b => P (Sum.inr b)] (f : α ⊕ β → ℝ) : ∑ a ∈ (A.disjSum B).filter P, f a =
      ∑ a ∈ A.filter (fun a => P (Sum.inl a)), f (Sum.inl a) +
        ∑ b ∈ B.filter (fun b => P (Sum.inr b)), f (Sum.inr b) := by
  simp only [sum_filter, sum_disjSum]
  congr 1 <;> refine sum_congr rfl fun _ _ => ?_ <;> congr

/-- 一次归并，写成 `γe` 的形式。 -/
lemma stage (h : Geom T q Λ Fz U D) {α : Type*} [DecidableEq α] {s : α → Finset ι} {S : Finset α}
    (hS : ∀ a ∈ S, s a ⊆ Λ.image q) {V : Finset α → Prop}
    (hV : ∀ 𝒞 ⊆ S, V 𝒞 → ∀ a ∈ 𝒞, ∀ b ∈ 𝒞, a ≠ b → tch T s a b → link T Fz s a b)
    {γ : ι → ℝ} (hγ : ∀ x, 1 ≤ γ x) {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t + 1 = t') {μ : ℝ} (hμ0 : 0 ≤ μ) (hDμ : D * μ ≤ 1) {R : ι → ℝ}
    (hR : ∀ x, ∑ a ∈ S.filter (fun a => x ∈ s a), gw (γe Fz γ t') (s a) * w a ≤ R x)
    (hRμ : ∀ x ∈ Λ.image q \ Fz, R x ≤ μ) (x : ι) :
    ∑ Z ∈ (Λ.image q).powerset.filter (fun Z => x ∈ Z), gw (γe Fz γ t) Z * nact T s S V w Z ≤
      R x := by
  have h1 : ∀ x, ∑ a ∈ S.filter (fun a => x ∈ s a),
      gw (γe Fz γ t) (s a) * w a * Real.exp ((s a \ Fz).card) ≤ R x := fun x => by
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) (hR x)
    rw [← htt, ← gw_γe_succ]; ring
  exact (sum_gw_nact_le h.symm hS hV (one_le_γe hγ ht) hw hμ0 h.deg_nonneg
    (fun x hx => (h1 x).trans (hRμ x hx)) h.deg hDμ x).trans (h1 x)

/-- 原来的活动度经取闭包后在块 `x` 处的加权和。 -/
noncomputable def Mx (q : ι → ι) (Λ Fz : Finset ι) (C : ℝ) (γ : ι → ℝ) (k : Finset ι → ℝ) (x : ι) :
    ℝ :=
  ∑ X ∈ (polys Λ).filter (fun X => x ∈ X.image q),
    gw (γe Fz γ 4) (X.image q) * (C ^ (X \ Fz).card * k X)

/-- 小量的贡献。 -/
noncomputable def Ex (D C p ρ Γ : ℝ) : ℝ := D * (Real.exp 4 * Γ) ^ 8 * (C * p + 3 * ρ)

/-- **一步的数值界。** -/
theorem num_step (h : Geom T q Λ Fz U D) (hD1 : 1 ≤ D) {Sm : Finset (Finset ι)}
    (hSm : ∀ W ∈ Sm, W ⊆ U.image q) (hSm8 : ∀ W ∈ Sm, W.card ≤ 8)
    (hSmD : ∀ x, ((Sm.filter (fun W => x ∈ W)).card : ℝ) ≤ D)
    {γ : ι → ℝ} (hγ : ∀ x, 1 ≤ γ x) {Γ : ℝ} (hΓ1 : 1 ≤ Γ) (hΓ : ∀ x ∈ U.image q, γ x ≤ Γ)
    {C p ρ : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hρ : 0 ≤ ρ) {k : Finset ι → ℝ} (hk : ∀ X, 0 ≤ k X)
    {μ : ℝ} (hDμ : D * μ ≤ 1)
    (hμ : ∀ x ∈ Λ.image q \ Fz, Mx q Λ Fz C γ k x + Ex D C p ρ Γ ≤ μ) (hμ0 : 0 ≤ μ) (x : ι) :
    ∑ Z ∈ (Λ.image q).powerset.filter (fun Z => x ∈ Z), gw γ Z * kNew T q Λ Fz U Sm C p ρ k Z ≤
      Mx q Λ Fz C γ k x + if x ∈ U.image q then Ex D C p ρ Γ else 0 := by
  have hD0 : 0 ≤ D := h.deg_nonneg
  have hG1 : 1 ≤ Real.exp 4 * Γ := by nlinarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 4)]
  have hG8 : 1 ≤ (Real.exp 4 * Γ) ^ 8 := one_le_pow₀ hG1
  have hγ' : ∀ t : ℝ, 0 ≤ t → ∀ x, 1 ≤ γe Fz γ t x := fun t ht x => one_le_γe hγ ht x
  have hγN : ∀ t : ℝ, t ≤ 4 → ∀ x ∈ U.image q, γe Fz γ t x ≤ Real.exp 4 * Γ := by
    intro t ht x hx
    unfold γe
    rw [if_neg (h.n_fz hx), mul_comm]
    exact mul_le_mul (Real.exp_le_exp.2 ht) (hΓ x hx) (zero_le_one.trans (hγ x)) (Real.exp_pos _).le
  have hgW : ∀ t : ℝ, 0 ≤ t → t ≤ 4 → ∀ W ∈ Sm, gw (γe Fz γ t) W ≤ (Real.exp 4 * Γ) ^ 8 := by
    intro t ht0 ht W hW
    calc gw (γe Fz γ t) W ≤ ∏ _x ∈ W, (Real.exp 4 * Γ) :=
          prod_le_prod (fun x _ => zero_le_one.trans (hγ' t ht0 x))
            fun x hx => hγN t ht x (hSm W hW hx)
      _ = (Real.exp 4 * Γ) ^ W.card := by rw [prod_const]
      _ ≤ _ := pow_le_pow_right₀ hG1 (hSm8 W hW)
  have hWsum : ∀ t : ℝ, 0 ≤ t → t ≤ 4 → ∀ x, ∑ W ∈ Sm.filter (fun W => x ∈ W),
      gw (γe Fz γ t) W * ρ ≤ if x ∈ U.image q then D * (Real.exp 4 * Γ) ^ 8 * ρ else 0 := by
    intro t ht0 ht x
    split_ifs with hx
    · calc _ ≤ ∑ W ∈ Sm.filter (fun W => x ∈ W), (Real.exp 4 * Γ) ^ 8 * ρ :=
            sum_le_sum fun W hW => mul_le_mul_of_nonneg_right (hgW t ht0 ht W (mem_filter.1 hW).1) hρ
        _ = ((Sm.filter (fun W => x ∈ W)).card : ℝ) * ((Real.exp 4 * Γ) ^ 8 * ρ) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ D * ((Real.exp 4 * Γ) ^ 8 * ρ) := mul_le_mul_of_nonneg_right (hSmD x) (by positivity)
        _ = _ := by ring
    · refine le_of_eq (sum_eq_zero fun W hW => ?_)
      exact absurd (hSm W (mem_filter.1 hW).1 (mem_filter.1 hW).2) hx
  set P8 : ℝ := (Real.exp 4 * Γ) ^ 8 with hP8
  have hP80 : 0 ≤ P8 := zero_le_one.trans hG8
  have hMx0 : ∀ x, 0 ≤ Mx q Λ Fz C γ k x := fun x => sum_nonneg fun X _ =>
    mul_nonneg (gw_nonneg (hγ' 4 (by norm_num)) _) (mul_nonneg (pow_nonneg hC _) (hk X))
  have hw1 : ∀ a, 0 ≤ w1 Fz U C p k a := by
    rintro (X | i)
    · exact mul_nonneg (pow_nonneg hC _) (hk X)
    · simp only [w1, Sum.elim_inr]; split_ifs <;> positivity
  -- 第一次归并
  have hR1 : ∀ x, ∑ a ∈ ((polys Λ).disjSum Λ).filter (fun a => x ∈ cl q a),
      gw (γe Fz γ 4) (cl q a) * w1 Fz U C p k a ≤
        Mx q Λ Fz C γ k x + if x ∈ U.image q then D * P8 * (C * p) else 0 := by
    intro x
    rw [sum_disjSum_filter]
    refine add_le_add le_rfl ?_
    have e1 : ∀ i ∈ Λ.filter (fun b => x ∈ cl q (Sum.inr b)),
        gw (γe Fz γ 4) (cl q (Sum.inr i)) * w1 Fz U C p k (Sum.inr i) ≤
          if i ∈ U then P8 * (C * p) else 0 := by
      intro i _
      simp only [w1, Sum.elim_inr, cl]
      split_ifs with hi
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [gw, prod_singleton]
        exact (hγN 4 le_rfl _ (mem_image_of_mem q hi)).trans (le_self_pow₀ hG1 (by norm_num))
      · rw [mul_zero]
    refine (sum_le_sum e1).trans ?_
    rw [← sum_filter]
    have e2 : (Λ.filter (fun b => x ∈ cl q (Sum.inr b))).filter (fun i => i ∈ U) =
        U.filter (fun i => q i = x) := by
      ext i
      simp only [mem_filter, cl, Sum.elim_inr, mem_singleton]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1.symm⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨h.u_sub h2, h1.symm⟩, h2⟩
    rw [e2, sum_const, nsmul_eq_mul]
    split_ifs with hx
    · calc _ ≤ D * (P8 * (C * p)) := mul_le_mul_of_nonneg_right (h.fib x hx) (by positivity)
        _ = _ := by ring
    · rw [filter_false_of_mem fun i hi (he : q i = x) => hx (he ▸ mem_image_of_mem q hi)]; simp
  have hEx : ∀ {a : ℝ}, a ≤ Ex D C p ρ Γ → ∀ x ∈ Λ.image q \ Fz,
      Mx q Λ Fz C γ k x + (if x ∈ U.image q then a else 0) ≤ μ := by
    intro a ha x hx
    refine le_trans (add_le_add le_rfl ?_) (hμ x hx)
    split_ifs
    · exact ha
    · unfold Ex; positivity
  have hE1 : D * P8 * (C * p) ≤ Ex D C p ρ Γ := by
    unfold Ex; rw [← hP8]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have S1 := stage h (s := cl q) (S := (polys Λ).disjSum Λ) (V := V₁ T U) (t := 3) (t' := 4) (by
      intro a ha
      rcases mem_disjSum.1 ha with ⟨X, hX, rfl⟩ | ⟨i, hi, rfl⟩
      · exact image_subset_image (mem_polys.1 hX).1
      · exact singleton_subset_iff.2 (mem_image_of_mem q hi))
    (fun 𝒞 h𝒞 hV => link₁ h h𝒞 hV) hγ hw1 (by norm_num) (by norm_num) hμ0 hDμ hR1 (hEx hE1)
  -- `(e^F - 1)^+`
  have hE2 : D * P8 * ρ ≤ Ex D C p ρ Γ := by
    unfold Ex; rw [← hP8]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hC hp]) (by positivity)
  have SJ := stage h (s := id) (S := Sm) (V := fun _ => True) (t := 3) (t' := 4)
    (fun W hW => (hSm W hW).trans h.n_sub) (by
      rintro 𝒞 h𝒞 - W hW W' hW' hne (rfl | hna)
      · exact absurd rfl hne
      · simp only [Apart] at hna
        push Not at hna
        obtain ⟨x, hx, y, hy, ht⟩ := hna
        exact ⟨x, mem_sdiff.2 ⟨hx, h.n_fz (hSm W (h𝒞 hW) hx)⟩, y,
          mem_sdiff.2 ⟨hy, h.n_fz (hSm W' (h𝒞 hW') hy)⟩, ht⟩) hγ (fun _ => hρ) (by norm_num)
    (by norm_num) hμ0 hDμ (hWsum 4 (by norm_num) le_rfl) (fun x hx => by
      have := hEx hE2 x hx; linarith [hMx0 x])
  -- 第二次归并
  have hs1 : ∀ Y, 0 ≤ s1 T q Λ Fz U C p k Y := fun Y => nact_nonneg hw1 Y
  have hjn : ∀ Y, 0 ≤ jn T Sm ρ Y := fun Y => nact_nonneg (fun _ => hρ) Y
  have hsubp : ∀ x, (polys (Λ.image q)).filter (fun Y => x ∈ Y) ⊆
      (Λ.image q).powerset.filter (fun Z => x ∈ Z) := fun x Y hY =>
    mem_filter.2 ⟨mem_powerset.2 (mem_polys.1 (mem_filter.1 hY).1).1, (mem_filter.1 hY).2⟩
  have hw2 : ∀ a : Finset ι ⊕ Finset ι, 0 ≤ Sum.elim (fun Y => s1 T q Λ Fz U C p k Y + jn T Sm ρ Y)
      (fun _ => ρ) a := by
    rintro (Y | W)
    · exact add_nonneg (hs1 Y) (hjn Y)
    · exact hρ
  have hR2 : ∀ x, ∑ a ∈ ((polys (Λ.image q)).disjSum Sm).filter (fun a => x ∈ Sum.elim id id a),
      gw (γe Fz γ 3) (Sum.elim id id a) *
        Sum.elim (fun Y => s1 T q Λ Fz U C p k Y + jn T Sm ρ Y) (fun _ => ρ) a ≤
      Mx q Λ Fz C γ k x + if x ∈ U.image q then D * P8 * (C * p + 2 * ρ) else 0 := by
    intro x
    rw [sum_disjSum_filter]
    simp only [Sum.elim_inl, Sum.elim_inr, id, mul_add, sum_add_distrib]
    have e1 := (sum_le_sum_of_subset_of_nonneg (f := fun Z => gw (γe Fz γ 3) Z * s1 T q Λ Fz U C p k Z)
      (hsubp x) fun Z _ _ => mul_nonneg (gw_nonneg (hγ' 3 (by norm_num)) _) (hs1 Z)).trans (S1 x)
    have e2 := (sum_le_sum_of_subset_of_nonneg (f := fun Z => gw (γe Fz γ 3) Z * jn T Sm ρ Z)
      (hsubp x) fun Z _ _ => mul_nonneg (gw_nonneg (hγ' 3 (by norm_num)) _) (hjn Z)).trans (SJ x)
    have e3 := hWsum 3 (by norm_num) (by norm_num) x
    refine (add_le_add (add_le_add e1 e2) e3).trans (le_of_eq ?_)
    split_ifs <;> ring
  have hE3 : D * P8 * (C * p + 2 * ρ) ≤ Ex D C p ρ Γ := by
    unfold Ex; rw [← hP8]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have S2 := stage h (s := Sum.elim id id) (S := (polys (Λ.image q)).disjSum Sm) (V := Valid T)
    (t := 2) (t' := 3) (by
      intro a ha
      rcases mem_disjSum.1 ha with ⟨Y, hY, rfl⟩ | ⟨W, hW, rfl⟩
      · exact (mem_polys.1 hY).1
      · exact (hSm W hW).trans h.n_sub)
    (fun 𝒞 h𝒞 hV => link₂ h hSm h𝒞 hV) hγ hw2 (by norm_num) (by norm_num) hμ0 hDμ hR2 (hEx hE3)
  -- 第三次归并
  have hs2 : ∀ Y, 0 ≤ s2 T q Λ Fz U Sm C p ρ k Y := fun Y => nact_nonneg hw2 Y
  have h' := h.id_step hD1
  have hw3 : ∀ a : Finset ι ⊕ ι, 0 ≤ Sum.elim (s2 T q Λ Fz U Sm C p ρ k)
      (fun l => if l ∈ U.image q then ρ else 0) a := by
    rintro (Y | l)
    · exact hs2 Y
    · simp only [Sum.elim_inr]; split_ifs
      · exact hρ
      · exact le_rfl
  have hR3 : ∀ x, ∑ a ∈ ((polys (Λ.image q)).disjSum (Λ.image q)).filter (fun a => x ∈ cl id a),
      gw (γe Fz γ 2) (cl id a) * Sum.elim (s2 T q Λ Fz U Sm C p ρ k)
        (fun l => if l ∈ U.image q then ρ else 0) a ≤
      Mx q Λ Fz C γ k x + if x ∈ U.image q then Ex D C p ρ Γ else 0 := by
    intro x
    rw [sum_disjSum_filter]
    simp only [cl, Sum.elim_inl, Sum.elim_inr, image_id, id]
    have e1 := (sum_le_sum_of_subset_of_nonneg
      (f := fun Z => gw (γe Fz γ 2) Z * s2 T q Λ Fz U Sm C p ρ k Z)
      (hsubp x) fun Z _ _ => mul_nonneg (gw_nonneg (hγ' 2 (by norm_num)) _) (hs2 Z)).trans (S2 x)
    have e2 : ∑ b ∈ (Λ.image q).filter (fun b => x ∈ ({b} : Finset ι)),
        gw (γe Fz γ 2) {b} * (if b ∈ U.image q then ρ else 0) ≤
          if x ∈ U.image q then D * P8 * ρ else 0 := by
      have e4 : ∀ b ∈ (Λ.image q).filter (fun b => x ∈ ({b} : Finset ι)),
          gw (γe Fz γ 2) {b} * (if b ∈ U.image q then ρ else 0) ≤
            if x ∈ U.image q then D * P8 * ρ else 0 := by
        intro b hb
        have hbx : x = b := mem_singleton.1 (mem_filter.1 hb).2
        subst hbx
        split_ifs with hx
        · refine mul_le_mul_of_nonneg_right ?_ hρ
          rw [gw, prod_singleton]
          refine (hγN 2 (by norm_num) _ hx).trans ((le_self_pow₀ hG1 (by norm_num : 8 ≠ 0)).trans ?_)
          nlinarith
        · rw [mul_zero]
      refine (sum_le_sum e4).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have e5 : (((Λ.image q).filter (fun b => x ∈ ({b} : Finset ι))).card : ℝ) ≤ 1 := by
        have : (Λ.image q).filter (fun b => x ∈ ({b} : Finset ι)) ⊆ {x} := fun b hb => by
          rw [mem_singleton]; exact (mem_singleton.1 (mem_filter.1 hb).2).symm
        exact_mod_cast (card_le_card this).trans (card_singleton _).le
      refine (mul_le_mul_of_nonneg_right e5 ?_).trans (one_mul _).le
      split_ifs <;> positivity
    refine (add_le_add e1 e2).trans (le_of_eq ?_)
    unfold Ex; rw [← hP8]
    split_ifs <;> ring
  have himg : (Λ.image q).image id = Λ.image q := image_id
  have hSrc : ∀ a ∈ (polys (Λ.image q)).disjSum (Λ.image q), cl id a ⊆ (Λ.image q).image id := by
    intro a ha
    rw [himg]
    rcases mem_disjSum.1 ha with ⟨Y, hY, rfl⟩ | ⟨i, hi, rfl⟩
    · simp only [cl, Sum.elim_inl, image_id]; exact (mem_polys.1 hY).1
    · exact singleton_subset_iff.2 hi
  have S3 := stage h' (s := cl id) (S := (polys (Λ.image q)).disjSum (Λ.image q))
    (V := V₁ T (U.image q)) (t := 1) (t' := 2) hSrc
    (fun 𝒞 h𝒞 hV => link₁ h' h𝒞 hV) hγ hw3 (by norm_num) (by norm_num) hμ0 hDμ hR3
    (by rw [himg]; exact hEx le_rfl) x
  rw [himg] at S3
  refine le_trans (sum_le_sum fun Z hZ => ?_) S3
  have hs3 : 0 ≤ s3 T q Λ Fz U Sm C p ρ k Z := nact_nonneg hw3 Z
  have e6 : (2 : ℝ) ^ (Z ∩ U.image q).card ≤ Real.exp (1 * (Z \ Fz).card) := by
    rw [one_mul, ← mul_one ((Z \ Fz).card : ℝ), Real.exp_nat_mul]
    have e7 : (Z ∩ U.image q).card ≤ (Z \ Fz).card := card_le_card fun y hy =>
      mem_sdiff.2 ⟨(mem_inter.1 hy).1, h.n_fz (mem_inter.1 hy).2⟩
    have e8 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (pow_le_pow_right₀ (by norm_num) e7).trans (pow_le_pow_left₀ (by norm_num) e8 _)
  rw [gw_γe]
  calc gw γ Z * kNew T q Λ Fz U Sm C p ρ k Z
      = gw γ Z * 2 ^ (Z ∩ U.image q).card * s3 T q Λ Fz U Sm C p ρ k Z := by rw [kNew]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left e6 (gw_nonneg hγ _)) hs3

end

end Step

end ConformalPhi4
