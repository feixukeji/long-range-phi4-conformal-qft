/-
归并公式 (9.1)：`e^{-V'(Z₀)} 1_{Z₀}` 与单位之差。

* `unitF Z₀`：由第 `i` 层的 `𝖪_i` 得到的单位活动度，`InsZ_unit`：它的插入就是配分函数 `𝒵_i`；
* `corrF Z₀`：单位减去 `e^{-V(Z₀)} 1_{Z₀}`，`corrF_bd` 是范数的界，`corr_sum` 是加权和，`O(β)`。
-/
import ConformalPhi4.InsMain
import ConformalPhi4.Prop155

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L}

/-- 与 `Z₀` 接触的非空族。 -/
noncomputable def cf (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (i : ℕ) (Z₀ X : Finset Blk) :
    Finset (Finset (Finset Blk)) :=
  (fat (Tch L) (tl L Om i) Z₀).filter fun 𝒜 => Z₀ ∪ U 𝒜 = X ∧ 𝒜.Nonempty

/-- `corrF` 的数值界。 -/
noncomputable def cn (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (i : ℕ) (k : Finset Blk → ℝ)
    (Z₀ X : Finset Blk) : ℝ := ∑ 𝒜 ∈ cf L Om i Z₀ X, 8 ^ Z₀.card * ∏ Y ∈ 𝒜, k Y

/-- 并集上的和。 -/
lemma sum_biUnion_le' {α ι : Type*} [DecidableEq α] [DecidableEq ι] {g : ι → ℝ} (hg : ∀ Y, 0 ≤ g Y)
    (A : Finset α) (t : α → Finset ι) : ∑ Y ∈ A.biUnion t, g Y ≤ ∑ a ∈ A, ∑ Y ∈ t a, g Y := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 := sum_union_inter (s₁ := t a) (s₂ := A.biUnion t) (f := g)
    have h2 : 0 ≤ ∑ Y ∈ t a ∩ A.biUnion t, g Y := sum_nonneg fun Y _ => hg Y
    linarith

section num

variable {Om : ℕ → Finset (Fin 3 → ℤ)} {i : ℕ} {k : Finset Blk → ℝ}

lemma cf_mem {Z₀ X : Finset Blk} {𝒜 : Finset (Finset Blk)} (h : 𝒜 ∈ cf L Om i Z₀ X) :
    (∀ Y ∈ 𝒜, Y ∈ polys (tl L Om i) ∧ ¬ Apart (Tch L) Z₀ Y) ∧ Z₀ ∪ U 𝒜 = X ∧ 𝒜.Nonempty := by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
  obtain ⟨h4, h5⟩ := mem_filter.1 h1
  obtain ⟨h6, h7⟩ := mem_fams.1 h4
  exact ⟨fun Y hY => ⟨mem_polys.2 ⟨h6 Y hY, h7.1 Y hY⟩, h5 Y hY⟩, h2, h3⟩

lemma cn_nonneg (hk : ∀ X, 0 ≤ k X) (Z₀ X : Finset Blk) : 0 ≤ cn L Om i k Z₀ X :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (prod_nonneg fun Y _ => hk Y)

/-- 含第 0 层的块时为零。 -/
lemma cn_lev0 (hk0 : ∀ Y ⊆ tl L Om i, ∀ x ∈ Y, x.lev = 0 → k Y = 0) {Z₀ X : Finset Blk}
    (hZ : ∀ l ∈ Z₀, 1 ≤ l.lev) {x : Blk} (hx : x ∈ X) (hx0 : x.lev = 0) : cn L Om i k Z₀ X = 0 := by
  refine sum_eq_zero fun 𝒜 h𝒜 => ?_
  obtain ⟨h1, h2, _⟩ := cf_mem h𝒜
  rw [← h2] at hx
  rcases mem_union.1 hx with h3 | h3
  · have := hZ x h3; omega
  · obtain ⟨Y, hY, hxY⟩ := mem_U.1 h3
    rw [prod_eq_zero hY (hk0 Y (mem_polys.1 (h1 Y hY).1).1 x hxY hx0), mul_zero]

/-- 不连通时为零。 -/
lemma cf_conn {M : Type*} [CommRing M] {g : Finset Blk → M}
    (hg : ∀ Y, ¬ Conn (Tch L) Y → g Y = 0) {Z₀ X : Finset Blk} (hZ : Conn (Tch L) Z₀)
    (hX : ¬ Conn (Tch L) X) {𝒜 : Finset (Finset Blk)} (h𝒜 : 𝒜 ∈ cf L Om i Z₀ X) :
    ∏ Y ∈ 𝒜, g Y = 0 := by
  obtain ⟨h1, h2, _⟩ := cf_mem h𝒜
  by_contra hne
  have h3 : ∀ Y ∈ 𝒜, Conn (Tch L) Y := fun Y hY => by
    by_contra h4; exact hne (prod_eq_zero hY (hg Y h4))
  refine hX ?_
  have h4 : X = supp id (insert Z₀ 𝒜) := by
    rw [← h2, supp, biUnion_insert]; rfl
  rw [h4]
  refine conn_supp ⟨insert_nonempty _ _, fun 𝒮 hs hne hcl => ?_⟩ fun Y hY => ?_
  · have h5 : Z₀ ∈ 𝒮 := by
      by_contra h6
      obtain ⟨Y, hY⟩ := hne
      rcases mem_insert.1 (hs hY) with rfl | hY'
      · exact h6 hY
      · refine hcl Y hY Z₀ (mem_insert_self _ _) h6 (Or.inr fun h7 => (h1 Y hY').2 ?_)
        exact apart_symm (fun _ _ => tch_symm) h7
    refine subset_antisymm hs fun Y hY => ?_
    rcases mem_insert.1 hY with rfl | hY'
    · exact h5
    · by_contra h6
      exact hcl Z₀ h5 Y hY h6 (Or.inr (h1 Y hY').2)
  · rcases mem_insert.1 hY with rfl | hY'
    · exact hZ
    · exact h3 Y hY'

attribute [local irreducible] Dg

/-- **`corrF` 的加权和。** -/
theorem corr_sum (h : Levels L Om) {γ : Blk → ℝ} (hγ : ∀ x, 1 ≤ γ x) (hk : ∀ X, 0 ≤ k X) {β : ℝ}
    (hβ : 0 ≤ β) (hsum : ∀ x, ∑ X ∈ (tl L Om i).powerset.filter (fun X => x ∈ X), gw γ X * k X ≤ β)
    (hDβ : 16 * Dg L * β ≤ 1) {Z₀ : Finset Blk} (hZ : Z₀ ⊆ tl L Om i) (h8 : Z₀.card ≤ 8)
    (S : Finset (Finset Blk)) :
    ∑ X ∈ S, gw γ X * cn L Om i k Z₀ X ≤ gw γ Z₀ * (8 ^ 8 * (32 * Dg L * β)) := by
  set 𝒯 := (polys (tl L Om i)).filter fun Y => ¬ Apart (Tch L) Z₀ Y with h𝒯
  set g : Finset Blk → ℝ := fun Y => gw γ Y * k Y with hg
  have hg0 : ∀ Y, 0 ≤ g Y := fun Y => mul_nonneg (gw_nonneg hγ Y) (hk Y)
  have hS0 : ∑ Y ∈ 𝒯, g Y ≤ 16 * Dg L * β := by
    have h1 : 𝒯 ⊆ Z₀.biUnion fun z => ((tl L Om i).filter (Tch L z)).biUnion fun x =>
        (tl L Om i).powerset.filter fun X => x ∈ X := by
      intro Y hY
      obtain ⟨h2, h3⟩ := mem_filter.1 hY
      unfold Apart at h3
      push Not at h3
      obtain ⟨z, hz, x, hx, hzx⟩ := h3
      have h4 := (mem_polys.1 h2).1
      exact mem_biUnion.2 ⟨z, hz, mem_biUnion.2 ⟨x, mem_filter.2 ⟨h4 hx, hzx⟩,
        mem_filter.2 ⟨mem_powerset.2 h4, hx⟩⟩⟩
    have h2 : ∀ z ∈ Z₀, ∑ Y ∈ ((tl L Om i).filter (Tch L z)).biUnion
        (fun x => (tl L Om i).powerset.filter fun X => x ∈ X), g Y ≤ 2 * Dg L * β := by
      intro z hz
      refine (sum_biUnion_le' hg0 _ _).trans ((sum_le_sum fun x _ => hsum x).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hβ
      have h3 := deg_tl h i (hZ hz)
      calc (((tl L Om i).filter (Tch L z)).card : ℝ) ≤ ((2 * Dg L : ℕ) : ℝ) := Nat.cast_le.2 h3
        _ = _ := by push_cast; ring
    calc _ ≤ _ := sum_le_sum_of_subset_of_nonneg h1 fun Y _ _ => hg0 Y
      _ ≤ ∑ z ∈ Z₀, 2 * Dg L * β := (sum_biUnion_le' hg0 _ _).trans (sum_le_sum h2)
      _ = Z₀.card * (2 * Dg L * β) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 8 * (2 * Dg L * β) := mul_le_mul_of_nonneg_right (by exact_mod_cast h8)
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hβ)
      _ = _ := by ring
  have hS1 : 0 ≤ ∑ Y ∈ 𝒯, g Y := sum_nonneg fun Y _ => hg0 Y
  -- 非空族之和
  have h1 : ∑ 𝒜 ∈ 𝒯.powerset.filter Finset.Nonempty, ∏ Y ∈ 𝒜, g Y ≤ 32 * Dg L * β := by
    have h2 := prod_one_add (f := g) 𝒯
    have h3 : 𝒯.powerset = insert ∅ (𝒯.powerset.filter Finset.Nonempty) := by
      ext 𝒜
      simp only [mem_insert, mem_filter, mem_powerset]
      constructor
      · intro h4
        rcases 𝒜.eq_empty_or_nonempty with h5 | h5
        · exact Or.inl h5
        · exact Or.inr ⟨h4, h5⟩
      · rintro (rfl | h4)
        · exact empty_subset _
        · exact h4.1
    rw [h3, sum_insert (fun h4 => by simpa using (mem_filter.1 h4).2), prod_empty] at h2
    have h4 : ∏ Y ∈ 𝒯, (1 + g Y) ≤ Real.exp (∑ Y ∈ 𝒯, g Y) := by
      rw [Real.exp_sum]
      refine prod_le_prod (fun Y _ => by linarith [hg0 Y]) fun Y _ => ?_
      rw [add_comm]; exact Real.add_one_le_exp _
    have h5 := Real.abs_exp_sub_one_le (x := ∑ Y ∈ 𝒯, g Y)
      (by rw [abs_of_nonneg hS1]; exact hS0.trans hDβ)
    rw [abs_of_nonneg hS1] at h5
    have h6 := (abs_le.1 h5).2
    linarith
  have hw0 : 0 ≤ gw γ Z₀ * 8 ^ 8 := mul_nonneg (gw_nonneg hγ _) (by norm_num)
  calc _ = ∑ p ∈ S.sigma (cf L Om i Z₀), gw γ p.1 * (8 ^ Z₀.card * ∏ Y ∈ p.2, k Y) := by
        rw [sum_sigma]
        exact sum_congr rfl fun X _ => by rw [cn, mul_sum]
    _ ≤ ∑ 𝒜 ∈ 𝒯.powerset.filter Finset.Nonempty, gw γ Z₀ * 8 ^ 8 * ∏ Y ∈ 𝒜, g Y := by
        refine sum_le_of_injOn (fun p => p.2) (fun 𝒜 _ => mul_nonneg hw0 (prod_nonneg fun Y _ =>
          hg0 Y)) (fun p hp => ?_) (fun p hp p' hp' he => ?_) fun p hp => ?_
        · obtain ⟨h2, _, h3⟩ := cf_mem (mem_sigma.1 hp).2
          exact mem_filter.2 ⟨mem_powerset.2 fun Y hY => mem_filter.2 (h2 Y hY), h3⟩
        · obtain ⟨_, h2, _⟩ := cf_mem (mem_sigma.1 hp).2
          obtain ⟨_, h3, _⟩ := cf_mem (mem_sigma.1 hp').2
          obtain ⟨X, 𝒜⟩ := p
          obtain ⟨X', 𝒜'⟩ := p'
          simp only at he h2 h3
          subst he; subst h2; subst h3; rfl
        · obtain ⟨_, h2, _⟩ := cf_mem (mem_sigma.1 hp).2
          have h3 : gw γ p.1 ≤ gw γ Z₀ * ∏ Y ∈ p.2, gw γ Y := by
            rw [← h2]
            exact (gw_union_le hγ _ _).trans (mul_le_mul_of_nonneg_left
              (gw_supp_le (s := id) hγ p.2) (gw_nonneg hγ _))
          have h4 : (8 : ℝ) ^ Z₀.card ≤ 8 ^ 8 := pow_le_pow_right₀ (by norm_num) h8
          have h5 : 0 ≤ ∏ Y ∈ p.2, k Y := prod_nonneg fun Y _ => hk Y
          calc _ ≤ (gw γ Z₀ * ∏ Y ∈ p.2, gw γ Y) * (8 ^ 8 * ∏ Y ∈ p.2, k Y) :=
                mul_le_mul h3 (mul_le_mul_of_nonneg_right h4 h5) (mul_nonneg (by positivity) h5)
                  (mul_nonneg (gw_nonneg hγ _) (prod_nonneg fun Y _ => gw_nonneg hγ Y))
            _ = _ := by rw [prod_mul_distrib]; ring
    _ = gw γ Z₀ * 8 ^ 8 * ∑ 𝒜 ∈ 𝒯.powerset.filter Finset.Nonempty, ∏ Y ∈ 𝒜, g Y := by rw [mul_sum]
    _ ≤ gw γ Z₀ * 8 ^ 8 * (32 * Dg L * β) := mul_le_mul_of_nonneg_left h1 hw0
    _ = _ := by ring

end num

namespace Bulk

variable (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ) (x₀ : Blk)

/-- 单位活动度。 -/
noncomputable def unitF (i : ℕ) (Z₀ X : Finset Blk) (φ : 𝔽) : ℝ :=
  unitA (Tch L) (tl L Om i) (fun x => Real.exp (-B.Vv V0 x φ)) (fun Y => B.Kv Om V0 i Y φ) Z₀ X

/-- 单位活动度中至少有一个聚合物的部分。 -/
noncomputable def corrF (i : ℕ) (Z₀ X : Finset Blk) (φ : 𝔽) : ℝ :=
  ∑ 𝒜 ∈ cf L Om i Z₀ X, (∏ l ∈ Z₀ \ U 𝒜, Real.exp (-B.Vv V0 l φ)) * ∏ Y ∈ 𝒜, B.Kv Om V0 i Y φ

variable {B Om V0 x₀} {κ₀ cP R : ℝ} {i : ℕ}

lemma unitF_split (i : ℕ) (Z₀ X : Finset Blk) (φ : 𝔽) :
    B.unitF Om V0 i Z₀ X φ =
      (if X = Z₀ then ∏ l ∈ Z₀, Real.exp (-B.Vv V0 l φ) else 0) + B.corrF Om V0 i Z₀ X φ :=
  unitA_split _ _ _ _ _

/-- 插入的配分函数写成 `∑ w(X) 𝒵(𝕋 ∖ X)`。 -/
lemma InsZ_eq (h : Levels L Om) (h0 : x₀ ∈ act Om 0) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (φ : 𝔽) :
    B.InsZ Om V0 x₀ i w φ = ∑ X ∈ (polys (tl L Om i)).filter (fun X => yv L Om x₀ i ∈ X),
      w X φ * gOut (Tch L) (tl L Om i) (fun x => Real.exp (-B.Vv V0 x φ))
        (fun Y => B.Kv Om V0 i Y φ) X := by
  rw [InsZ, gasOn_anchor (tch_refl h.odd.pos) (fun _ _ => tch_symm) (yv_mem h h0 i) (z0_self _ _)]
  refine sum_congr rfl fun X hX => ?_
  have h1 := (mem_filter.1 hX).2
  rw [Kh, if_pos h1]
  congr 1
  refine gOut_congr (tch_refl h.odd.pos) (fun x _ hx => z0_ne _ fun he => hx (he ▸ h1))
    fun Y _ hd => ?_
  rw [Kh, if_neg fun h2 => disjoint_left.1 hd h1 h2]

/-- **单位的插入是配分函数。** -/
lemma InsZ_unit (h : Levels L Om) (h0 : x₀ ∈ act Om 0) (i : ℕ) {Z₀ : Finset Blk}
    (hZ : Z₀ ⊆ tl L Om i) (hy : yv L Om x₀ i ∈ Z₀) (φ : 𝔽) :
    B.InsZ Om V0 x₀ i (B.unitF Om V0 i Z₀) φ = B.ZZ Om V0 i φ := by
  rw [InsZ_eq h h0, ZZ, gas_unit (tch_refl h.odd.pos) (fun _ _ => tch_symm) hZ, polys_filter]
  refine sum_subset (filter_subset _ _) fun X hX hn => ?_
  have h1 : B.unitF Om V0 i Z₀ X φ = 0 := by
    refine sum_eq_zero fun 𝒜 h𝒜 => absurd ?_ hn
    exact mem_filter.2 ⟨hX, (mem_filter.1 h𝒜).2 ▸ mem_union_left _ hy⟩
  exact mul_eq_zero_of_left h1 _

/-- 新的权的范数。 -/
lemma expV_bd (hE : B.Est κ₀ cP R) (hR : 2 < R) {l : Blk} (hl : 1 ≤ l.lev) :
    F.Bd {l} (fun φ => Real.exp (-B.V l φ)) 8 := by
  refine ⟨(B.nice_V l).neg.exp, fun φ f hf => ?_⟩
  have h1 := hE.B11 l hl (fun _ => 1) (fun W _ => by rw [norm_one]; linarith) φ f
    (hf l (mem_singleton_self l))
  have h2 : ∀ φ, ((Real.exp (-B.V l φ) : ℝ) : ℂ) = ((Real.exp (-B.E0 l) : ℝ) : ℂ) *
      Complex.exp (((-∑ x ∈ kids L {l}, B.Vt x φ : ℝ) : ℂ) +
        ∑ W ∈ sm L l, (1 : ℂ) * ((B.Fn W l φ : ℝ) : ℂ)) := by
    intro φ
    rw [B.flow l hl, E0]
    simp only [one_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    simp only [Fn, sum_add_distrib]; ring
  have hd : D2at (fun s : ℝ => Complex.exp (((-∑ x ∈ kids L {l}, B.Vt x (φ + s • f) : ℝ) : ℂ) +
      ∑ W ∈ sm L l, (1 : ℂ) * ((B.Fn W l (φ + s • f) : ℝ) : ℂ))) 0 := by
    refine D2at.cexp (D2at.add ?_ (D2at.sum _ fun W _ =>
      (d2at_const _ _).mul ((nice_Fn W l).d2 φ f 0)))
    exact ((Nice.sum _ fun x hx => (B.nice_Vt x).mono (singleton_subset_iff.2 hx)).neg :
      F.Nice (kids L {l}) fun φ => -∑ x ∈ kids L {l}, B.Vt x φ).d2 φ f 0
  simp only [h2]
  have h3 := J_smul_le ((Real.exp (-B.E0 l) : ℝ) : ℂ) hd
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h3
  have h4 : Real.exp (-B.E0 l) ≤ 2 := by
    have h5 := (abs_le.1 (hE.B12 l)).1
    calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 2 := exp_log2
  rw [prod_singleton]
  calc _ ≤ _ := h3
    _ ≤ 2 * (4 * F.G l φ) := mul_le_mul h4 h1 (J_nonneg _ _) (by norm_num)
    _ = _ := by ring

/-- **`corrF` 的范数**。 -/
theorem corrF_bd (hE : B.Est κ₀ cP R) (hR : 2 < R) (h : Levels L Om) {k : Finset Blk → ℝ}
    (hk : ∀ X, 0 ≤ k X) (hK : ∀ X ∈ polys (tl L Om i), F.Bd X (B.Kv Om V0 i X) (k X))
    {Z₀ : Finset Blk} (hZ : ∀ l ∈ Z₀, 1 ≤ l.lev) (X : Finset Blk) :
    F.Bd X (B.corrF Om V0 i Z₀ X) (cn L Om i k Z₀ X) := by
  refine (normSys F).sum _ fun 𝒜 h𝒜 => ?_
  obtain ⟨h1, h2, _⟩ := mem_filter.1 h𝒜
  obtain ⟨h3, h4⟩ := mem_fams.1 (mem_filter.1 h1).1
  have h5 : X = (Z₀ \ U 𝒜) ∪ U 𝒜 := by rw [← h2, sdiff_union_self_eq_union]
  rw [h5]
  have h6 : F.Bd (Z₀ \ U 𝒜) (fun φ => ∏ l ∈ Z₀ \ U 𝒜, Real.exp (-B.Vv V0 l φ)) (8 ^ Z₀.card) := by
    have h7 : ∀ S : Finset Blk, S ⊆ Z₀ →
        F.Bd S (fun φ => ∏ l ∈ S, Real.exp (-B.Vv V0 l φ)) (8 ^ S.card) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp only [prod_empty, card_empty, pow_zero]; exact (normSys F).one
      | insert a S ha ih =>
        intro hS
        have ha1 := hZ a (hS (mem_insert_self _ _))
        have h8 : (fun φ => Real.exp (-B.Vv V0 a φ)) = fun φ => Real.exp (-B.V a φ) := by
          funext φ; rw [Vv, if_neg (by omega)]
        have h9 := (normSys F).mul (disjoint_singleton_left.2 ha) (h8 ▸ expV_bd hE hR ha1)
          (ih ((subset_insert _ _).trans hS))
        rw [← insert_eq] at h9
        simp only [prod_insert ha, card_insert_of_notMem ha, pow_succ']
        exact h9
    exact (normSys F).mono (h7 _ sdiff_subset)
      (pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset))
  exact (normSys F).mul sdiff_disjoint h6
    ((normSys F).prod (tch_refl h.odd.pos) _ h4.2 fun Y hY => hK Y (mem_polys.2 ⟨h3 Y hY, h4.1 Y hY⟩))

end Bulk

end

end Flow

end ConformalPhi4
