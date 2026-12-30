/-
归并后的活动度的钉住界（引理 9.1(b) 的用法，允许一部分块“冻结”）。

对象 `a ∈ S` 有支集 `s a ⊆ Λ` 与权 `w a ≥ 0`；`Fz` 是冻结的块，两个对象只能通过不冻结的块接触。
`g(Z) = ∏_{x ∈ Z} γ(x)`，`γ ≥ 1`。若对每个不冻结的块 `x`，`∑_{a ∋ x} g(s a) w(a) e^{|s a ∖ Fz|} ≤ μ`，
每个块至多接触 `D` 个不冻结的块，`D μ ≤ 1`，则对每个块 `x`（冻结的也在内）

  `∑_{Z ∋ x} g(Z) ∑_{𝒞 连通, ⋃ s = Z} ∏ w ≤ ∑_{a ∋ x} g(s a) w(a) e^{|s a ∖ Fz|}`。

冻结的块上没有 `μ` 型的假设；支集全部冻结的对象在右边的因子恰是 `1`。
-/
import ConformalPhi4.ClusterBound
import ConformalPhi4.Extraction

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace ActBound

open Polymer Cluster Extraction

open Classical in
section

variable {ι α : Type*} [DecidableEq α] {T : ι → ι → Prop} {s : α → Finset ι}

/-- 通过不冻结的块接触。 -/
def link (T : ι → ι → Prop) (Fz : Finset ι) (s : α → Finset ι) (a b : α) : Prop :=
  ∃ x ∈ s a \ Fz, ∃ y ∈ s b \ Fz, T x y

/-- 两个对象都在 `S` 中的接触。 -/
def linkS (T : ι → ι → Prop) (Fz : Finset ι) (s : α → Finset ι) (S : Finset α) (a b : α) : Prop :=
  a ∈ S ∧ b ∈ S ∧ link T Fz s a b

/-- 块权的乘积。 -/
def gw (γ : ι → ℝ) (Z : Finset ι) : ℝ := ∏ x ∈ Z, γ x

lemma gw_nonneg {γ : ι → ℝ} (hγ : ∀ x, 1 ≤ γ x) (Z : Finset ι) : 0 ≤ gw γ Z :=
  prod_nonneg fun x _ => zero_le_one.trans (hγ x)

lemma one_le_gw {γ : ι → ℝ} (hγ : ∀ x, 1 ≤ γ x) (Z : Finset ι) : 1 ≤ gw γ Z := by
  unfold gw
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a Z ha ih => rw [prod_insert ha]; nlinarith [hγ a]

lemma gw_union_le {γ : ι → ℝ} (hγ : ∀ x, 1 ≤ γ x) (X Y : Finset ι) :
    gw γ (X ∪ Y) ≤ gw γ X * gw γ Y := by
  have h : gw γ (X ∪ Y) * gw γ (X ∩ Y) = gw γ X * gw γ Y := prod_union_inter
  have h1 := one_le_gw hγ (X ∩ Y)
  have h2 := gw_nonneg hγ (X ∪ Y)
  nlinarith

lemma gw_supp_le {γ : ι → ℝ} (hγ : ∀ x, 1 ≤ γ x) (𝒞 : Finset α) :
    gw γ (supp s 𝒞) ≤ ∏ a ∈ 𝒞, gw γ (s a) := by
  induction 𝒞 using Finset.induction_on with
  | empty => simp [supp, gw]
  | insert a 𝒞 ha ih =>
    rw [supp, biUnion_insert, prod_insert ha]
    exact (gw_union_le hγ _ _).trans (mul_le_mul_of_nonneg_left ih (gw_nonneg hγ _))

/-- 数值的归并活动度；`V` 是族的相容条件。 -/
noncomputable def nact (T : ι → ι → Prop) (s : α → Finset ι) (S : Finset α) (V : Finset α → Prop)
    (w : α → ℝ) (Z : Finset ι) : ℝ :=
  act T s S (fun 𝒞 => if V 𝒞 then ∏ a ∈ 𝒞, w a else 0) Z

lemma nact_nonneg {S : Finset α} {V : Finset α → Prop} {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (Z : Finset ι) : 0 ≤ nact T s S V w Z := by
  refine sum_nonneg fun 𝒞 _ => ?_
  split_ifs
  · exact prod_nonneg fun a _ => hw a
  · exact le_rfl

/-- 连通性只看不同对象之间的关系。 -/
lemma conn_congr {r r' : α → α → Prop} {𝒞 : Finset α}
    (h : ∀ a ∈ 𝒞, ∀ b ∈ 𝒞, a ≠ b → r a b → r' a b) (hc : Conn r 𝒞) : Conn r' 𝒞 := by
  refine ⟨hc.1, fun 𝒜 h𝒜 hne hcl => hc.2 𝒜 h𝒜 hne fun x hx y hy hyn hxy => ?_⟩
  exact hcl x hx y hy hyn (h x (h𝒜 hx) y hy (fun he => hyn (he ▸ hx)) hxy)

/-- **钉住界。** -/
theorem sum_gw_nact_le (hsymm : ∀ x y, T x y → T y x) {Λ Fz : Finset ι} {S : Finset α}
    (hS : ∀ a ∈ S, s a ⊆ Λ) {V : Finset α → Prop}
    (hV : ∀ 𝒞 ⊆ S, V 𝒞 → ∀ a ∈ 𝒞, ∀ b ∈ 𝒞, a ≠ b → tch T s a b → link T Fz s a b)
    {γ : ι → ℝ} (hγ : ∀ x, 1 ≤ γ x) {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) {μ D : ℝ} (hμ0 : 0 ≤ μ)
    (hD0 : 0 ≤ D) (hμ : ∀ x ∈ Λ \ Fz, ∑ a ∈ S.filter (fun a => x ∈ s a),
      gw γ (s a) * w a * Real.exp ((s a \ Fz).card) ≤ μ)
    (hD : ∀ x ∈ Λ \ Fz, (((Λ \ Fz).filter (T x)).card : ℝ) ≤ D) (hDμ : D * μ ≤ 1) (x : ι) :
    ∑ Z ∈ Λ.powerset.filter (fun Z => x ∈ Z), gw γ Z * nact T s S V w Z ≤
      ∑ a ∈ S.filter (fun a => x ∈ s a), gw γ (s a) * w a * Real.exp ((s a \ Fz).card) := by
  set w' : α → ℝ := fun a => gw γ (s a) * w a with hw'
  have hw'0 : ∀ a, 0 ≤ w' a := fun a => mul_nonneg (gw_nonneg hγ _) (hw a)
  set n : α → ℝ := fun a => ((s a \ Fz).card : ℝ) with hn
  set P : Finset α → ℝ := fun 𝒞 => ∏ a ∈ 𝒞, w' a with hP
  have hP0 : ∀ 𝒞, 0 ≤ P 𝒞 := fun 𝒞 => prod_nonneg fun a _ => hw'0 a
  set Q := (S.powerset.filter (Conn (tch T s))).filter V with hQ
  -- 第一步
  have h1 : ∑ Z ∈ Λ.powerset.filter (fun Z => x ∈ Z), gw γ Z * nact T s S V w Z ≤
      ∑ 𝒞 ∈ Q.filter (fun 𝒞 => x ∈ supp s 𝒞), P 𝒞 := by
    have h2 : ∀ Z, gw γ Z * nact T s S V w Z ≤ ∑ 𝒞 ∈ Q.filter (fun 𝒞 => supp s 𝒞 = Z), P 𝒞 := by
      intro Z
      have h3 : Q.filter (fun 𝒞 => supp s 𝒞 = Z) =
          ((S.powerset.filter (Conn (tch T s))).filter (fun 𝒞 => supp s 𝒞 = Z)).filter V := by
        ext 𝒞; simp only [hQ, mem_filter]; tauto
      rw [nact, act, mul_sum, h3, sum_filter V]
      refine sum_le_sum fun 𝒞 h𝒞 => ?_
      have h3 : supp s 𝒞 = Z := (mem_filter.1 h𝒞).2
      by_cases h4 : V 𝒞
      · rw [if_pos h4, if_pos h4, hP]
        simp only [hw', prod_mul_distrib]
        exact mul_le_mul_of_nonneg_right (h3 ▸ gw_supp_le hγ 𝒞) (prod_nonneg fun a _ => hw a)
      · rw [if_neg h4, if_neg h4, mul_zero]
    refine (sum_le_sum fun Z _ => h2 Z).trans ?_
    have h3 : ∑ Z ∈ Λ.powerset.filter (fun Z => x ∈ Z), ∑ 𝒞 ∈ Q.filter (fun 𝒞 => supp s 𝒞 = Z), P 𝒞 =
        ∑ Z ∈ Λ.powerset.filter (fun Z => x ∈ Z),
          ∑ 𝒞 ∈ (Q.filter (fun 𝒞 => x ∈ supp s 𝒞)).filter (fun 𝒞 => supp s 𝒞 = Z), P 𝒞 := by
      refine sum_congr rfl fun Z hZ => sum_congr ?_ fun _ _ => rfl
      ext 𝒞
      simp only [mem_filter]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨⟨h, (mem_filter.1 hZ).2⟩, rfl⟩
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
    rw [h3]
    rw [← sum_biUnion]
    · refine sum_le_sum_of_subset_of_nonneg (fun 𝒞 h𝒞 => ?_) fun 𝒞 _ _ => hP0 𝒞
      obtain ⟨Z, _, h⟩ := mem_biUnion.1 h𝒞
      exact (mem_filter.1 h).1
    · intro Z _ Z' _ hne
      exact disjoint_left.2 fun 𝒞 h h' => hne ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2)
  refine h1.trans ?_
  -- 第二步：挑出含 `x` 的对象
  have h4 : ∑ 𝒞 ∈ Q.filter (fun 𝒞 => x ∈ supp s 𝒞), P 𝒞 ≤
      ∑ a ∈ S.filter (fun a => x ∈ s a), ∑ 𝒞 ∈ Q.filter (fun 𝒞 => a ∈ 𝒞), P 𝒞 := by
    calc _ ≤ ∑ 𝒞 ∈ Q.filter (fun 𝒞 => x ∈ supp s 𝒞),
          ∑ a ∈ (S.filter (fun a => x ∈ s a)).filter (fun a => a ∈ 𝒞), P 𝒞 := by
          refine sum_le_sum fun 𝒞 h𝒞 => ?_
          obtain ⟨h5, h6⟩ := mem_filter.1 h𝒞
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 h6
          have haS := mem_powerset.1 (mem_filter.1 (mem_filter.1 h5).1).1 ha
          exact single_le_sum (f := fun _ => P 𝒞) (fun _ _ => hP0 𝒞)
            (mem_filter.2 ⟨mem_filter.2 ⟨haS, hxa⟩, ha⟩)
      _ ≤ ∑ 𝒞 ∈ Q, ∑ a ∈ (S.filter (fun a => x ∈ s a)).filter (fun a => a ∈ 𝒞), P 𝒞 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun 𝒞 _ _ =>
            sum_nonneg fun _ _ => hP0 𝒞
      _ = _ := by
          refine sum_comm' fun 𝒞 a => ?_
          simp only [mem_filter]
          tauto
  refine h4.trans (sum_le_sum fun a ha => ?_)
  obtain ⟨haS, hxa⟩ := mem_filter.1 ha
  set r : α → α → Prop := linkS T Fz s S with hr
  have hls : ∀ a b, r a b → r b a := by
    rintro a b ⟨ha, hb, x, hx, y, hy, h⟩; exact ⟨hb, ha, y, hy, x, hx, hsymm _ _ h⟩
  -- 第三步：钉住 `a`
  have h5 : ∑ 𝒞 ∈ Q.filter (fun 𝒞 => a ∈ 𝒞), P 𝒞 ≤ w' a * pinned r w' (S.erase a) a := by
    rw [pinned, mul_sum]
    refine sum_le_of_injOn (fun 𝒞 => 𝒞.erase a) ?_ ?_ ?_ ?_
    · intro 𝒞 _; exact mul_nonneg (hw'0 a) (hP0 𝒞)
    · intro 𝒞 h𝒞
      obtain ⟨h6, h7⟩ := mem_filter.1 h𝒞
      obtain ⟨h8, h9⟩ := mem_filter.1 h6
      obtain ⟨h10, h11⟩ := mem_filter.1 h8
      have h12 := mem_powerset.1 h10
      refine mem_filter.2 ⟨mem_powerset.2 (erase_subset_erase _ h12), ?_⟩
      rw [insert_erase h7]
      exact conn_congr (fun b hb c hc hne ht =>
        ⟨h12 hb, h12 hc, hV 𝒞 h12 h9 b hb c hc hne ht⟩) h11
    · intro 𝒞 h𝒞 𝒞' h𝒞' he
      rw [← insert_erase (mem_filter.1 h𝒞).2, ← insert_erase (mem_filter.1 h𝒞').2]
      exact congrArg (insert a) he
    · intro 𝒞 h𝒞
      exact (mul_prod_erase 𝒞 w' (mem_filter.1 h𝒞).2).symm.le
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (hw'0 a))
  have hsum : ∀ E, ∑ E' ∈ (S.erase a).filter (r E), w' E' * Real.exp (n E') ≤
      D * μ * n E := by
    intro E
    by_cases hE : E ∈ S
    swap
    · rw [filter_false_of_mem fun E' _ h => hE h.1, sum_empty]
      exact mul_nonneg (mul_nonneg hD0 hμ0) (Nat.cast_nonneg _)
    have hpos : ∀ E', 0 ≤ w' E' * Real.exp (n E') := fun E' =>
      mul_nonneg (hw'0 E') (Real.exp_pos _).le
    calc _ ≤ ∑ E' ∈ (S.erase a).filter (r E), ∑ y ∈ s E \ Fz,
          ∑ y' ∈ ((Λ \ Fz).filter (T y)).filter (fun y' => y' ∈ s E'),
            w' E' * Real.exp (n E') := by
          refine sum_le_sum fun E' hE' => ?_
          obtain ⟨-, hE'S, y, hy, y', hy', h⟩ := (mem_filter.1 hE').2
          obtain ⟨h7, h8⟩ := mem_sdiff.1 hy'
          have h9 : y' ∈ ((Λ \ Fz).filter (T y)).filter (fun y' => y' ∈ s E') :=
            mem_filter.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨hS _ hE'S h7, h8⟩, h⟩, h7⟩
          refine le_trans ?_ (single_le_sum (f := fun y => ∑ y' ∈ ((Λ \ Fz).filter (T y)).filter
            (fun y' => y' ∈ s E'), w' E' * Real.exp (n E'))
            (fun _ _ => sum_nonneg fun _ _ => hpos E') hy)
          exact single_le_sum (f := fun _ => w' E' * Real.exp (n E')) (fun _ _ => hpos E') h9
      _ = ∑ y ∈ s E \ Fz, ∑ E' ∈ (S.erase a).filter (r E),
          ∑ y' ∈ ((Λ \ Fz).filter (T y)).filter (fun y' => y' ∈ s E'),
            w' E' * Real.exp (n E') := sum_comm
      _ ≤ ∑ y ∈ s E \ Fz, D * μ := by
          refine sum_le_sum fun y hy => ?_
          have hyΛ : y ∈ Λ \ Fz := mem_sdiff.2 ⟨hS _ hE (mem_sdiff.1 hy).1, (mem_sdiff.1 hy).2⟩
          calc _ = ∑ y' ∈ (Λ \ Fz).filter (T y),
                ∑ E' ∈ ((S.erase a).filter (r E)).filter (fun E' => y' ∈ s E'),
                  w' E' * Real.exp (n E') := by
                refine sum_comm' fun E' y' => ?_
                simp only [mem_filter]; tauto
            _ ≤ ∑ y' ∈ (Λ \ Fz).filter (T y), μ := by
                refine sum_le_sum fun y' hy' => le_trans ?_ (hμ y' (mem_filter.1 hy').1)
                refine sum_le_sum_of_subset_of_nonneg (fun E' hE' => ?_) fun E' _ _ => hpos E'
                obtain ⟨h7, h8⟩ := mem_filter.1 hE'
                exact mem_filter.2 ⟨mem_of_mem_erase (mem_filter.1 h7).1, h8⟩
            _ ≤ D * μ := by
                rw [sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (hD y hyΛ) hμ0
      _ = D * μ * n E := by rw [sum_const, nsmul_eq_mul]; ring
  have h6 := pinned_le hls hw'0 (fun E => Nat.cast_nonneg _) hDμ (S.erase a) hsum a
    (notMem_erase _ _)
  refine h6.trans (Real.exp_le_exp.2 ?_)
  exact (mul_le_mul_of_nonneg_right hDμ (Nat.cast_nonneg _)).trans (one_mul _).le

end

end ActBound

end ConformalPhi4
