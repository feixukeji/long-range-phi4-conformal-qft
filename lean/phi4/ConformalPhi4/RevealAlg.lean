/-
§15.3：揭示算法。

胞腔 `c = (i, a)` 是第 `i` 层、位于 `L^i`-块 `a` 上的噪声，它产生的场支在 `a` 周围 `r` 个 `L^i`-块以内。
`p c σ` 是它的不正则的程度；`p ≥ 1` 时把 `N(c)`（距离 `≤ 2 L^{i+1}`）并入 `A_j`，`j ≥ max(1, i + 1 - p)`。
`Amp Q`：层 `≥ j` 的噪声在 `Q` 上产生的场的幅度过大。
`sb`：与胞腔无关的坏块（`𝖰` 之外、`D`、最粗的场）。

与文稿的差别：坏块只由“已揭示的胞腔与它们的噪声”决定，不记历史；幅度坏块的条件里写明影响它的胞腔都已揭示，
并且在它那里不算不正则。这样停止时的结论与文稿的引理 15.3 相同。
-/
import ConformalPhi4.MaxLevel
import ConformalPhi4.RevealSum

open Finset MeasureTheory

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

open Tiling ConformalPhi4.Lattice

/-- 算法的数据。 -/
structure Alg where
  L : ℕ
  J : ℕ
  odd : Odd L
  large : 180 ≤ L
  Bx : Finset Pos
  /-- 有关的胞腔 -/
  Cl : Finset Blk
  Cl_lev : ∀ c ∈ Cl, c.lev ≤ J
  r : ℕ
  r_le : 2 * r + 4 ≤ L
  /-- 不正则的程度 -/
  p : Blk → Yc → ℕ
  p_meas : ∀ c n, MeasurableSet {y | p c y = n}
  /-- 可以判定幅度的块 -/
  Qs : Finset Blk
  Qs_lev : ∀ Q ∈ Qs, 1 ≤ Q.lev
  sb : ℕ → Pos → Prop
  Amp : Blk → ({c // c ∈ Cl} → Yc) → Prop
  Amp_meas : ∀ Q, MeasurableSet {σ | Amp Q σ}
  /-- 只依赖影响 `Q` 的、层 `≥ j` 的胞腔 -/
  Amp_dep : ∀ Q σ τ, (∀ c : {c // c ∈ Cl}, Q.lev ≤ c.1.lev →
    (∀ k, 2 * |ctr L c.1 k - ctr L Q k| ≤ (2 * r + 1) * side L c.1 + side L Q) → σ c = τ c) → (Amp Q σ ↔ Amp Q τ)

namespace Alg

open Classical in
section

variable (A : Alg)

/-- 胞腔的类型。 -/
abbrev C := {c // c ∈ A.Cl}

/-- `c` 的场碰到 `Q`。 -/
def Infl (c Q : Blk) : Prop := ∀ k, 2 * |ctr A.L c k - ctr A.L Q k| ≤ (2 * A.r + 1) * side A.L c + side A.L Q

/-- `x` 碰到 `N(c)`。 -/
def NN (c x : Blk) : Prop := ∀ k, 2 * |ctr A.L c k - ctr A.L x k| ≤ (4 * A.L + 1) * side A.L c + side A.L x

/-- `c` 的起点 `max(1, i + 1 - p)`。 -/
def m (c : A.C) (y : Yc) : ℕ := max 1 (c.1.lev + 1 - A.p c.1 y)

/-- 幅度坏块。 -/
def AB (E : Finset A.C) (σ : A.C → Yc) (Q : Blk) : Prop :=
  Q ∈ A.Qs ∧ ¬ A.sb Q.lev Q.pos ∧
    (∀ c : A.C, Q.lev ≤ c.1.lev → A.Infl c.1 Q → c ∈ E ∧ A.p c.1 (σ c) + Q.lev ≤ c.1.lev) ∧ A.Amp Q σ

/-- 坏块。 -/
def bad (E : Finset A.C) (σ : A.C → Yc) (j : ℕ) (a : Pos) : Prop :=
  A.sb j a ∨ (∃ c ∈ E, 1 ≤ A.p c.1 (σ c) ∧ A.m c (σ c) ≤ j ∧ A.NN c.1 ⟨j, a⟩) ∨
    ∃ Q, A.AB E σ Q ∧ Q.lev ≤ j ∧ Sub A.L Q ⟨j, a⟩

/-- 当前的水平族。 -/
noncomputable def Ω (E : Finset A.C) (σ : A.C → Yc) : ℕ → Finset Pos := Om A.L A.J A.Bx (A.bad E σ)

/-- 外露。 -/
def Ex (Om : ℕ → Finset Pos) (c : Blk) : Prop :=
  ∃ b : Pos, (∀ k, |b k - c.pos k| ≤ A.r + 1) ∧ par A.L b ∉ Om (c.lev + 1)

/-- 外露而未揭示的胞腔。 -/
noncomputable def cand (E : Finset A.C) (σ : A.C → Yc) : Finset A.C := univ.filter fun c => c ∉ E ∧ A.Ex (A.Ω E σ) c.1

lemma pick_ex {S : Finset A.C} (h : S.Nonempty) : ∃ c ∈ S, ∀ d ∈ S, d.1.lev ≤ c.1.lev :=
  exists_max_image S (fun c => c.1.lev) h

/-- 层最高的一个。 -/
noncomputable def pick (S : Finset A.C) : Option A.C := if h : S.Nonempty then some (A.pick_ex h).choose else none

/-- **下一个揭示的胞腔。** -/
noncomputable def nxt (E : Finset A.C) (σ : A.C → Yc) : Option A.C := A.pick (A.cand E σ)

variable {A}

lemma pick_some {S : Finset A.C} {c : A.C} (h : A.pick S = some c) : c ∈ S ∧ ∀ d ∈ S, d.1.lev ≤ c.1.lev := by
  unfold pick at h
  split_ifs at h with h1
  obtain rfl := Option.some.inj h
  exact (A.pick_ex h1).choose_spec

lemma pick_none {S : Finset A.C} (h : A.pick S = none) : S = ∅ := by
  unfold pick at h
  split_ifs at h with h1
  exact not_nonempty_iff_eq_empty.1 h1

lemma mem_cand {E : Finset A.C} {σ : A.C → Yc} {c : A.C} : c ∈ A.cand E σ ↔ c ∉ E ∧ A.Ex (A.Ω E σ) c.1 := by
  simp [cand]

/-! ### 只依赖已揭示的部分 -/

lemma AB_dep {E : Finset A.C} {σ τ : A.C → Yc} (h : ∀ c ∈ E, σ c = τ c) (Q : Blk) : A.AB E σ Q ↔ A.AB E τ Q := by
  have key : ∀ {σ τ : A.C → Yc}, (∀ c ∈ E, σ c = τ c) → A.AB E σ Q → A.AB E τ Q := by
    rintro σ τ h ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun c hc hi => ?_, (A.Amp_dep Q σ τ fun c hc hi => h c (h3 c hc hi).1).1 h4⟩
    obtain ⟨h5, h6⟩ := h3 c hc hi
    exact ⟨h5, by rw [← h c h5]; exact h6⟩
  exact ⟨key h, key fun c hc => (h c hc).symm⟩

lemma bad_dep {E : Finset A.C} {σ τ : A.C → Yc} (h : ∀ c ∈ E, σ c = τ c) : A.bad E σ = A.bad E τ := by
  funext j a
  refine propext (or_congr Iff.rfl (or_congr (exists_congr fun c => and_congr_right fun hc => ?_)
    (exists_congr fun Q => and_congr_left fun _ => AB_dep h Q)))
  rw [h c hc]

lemma nxt_dep {E : Finset A.C} {σ τ : A.C → Yc} (h : ∀ c ∈ E, σ c = τ c) : A.nxt E σ = A.nxt E τ := by
  rw [nxt, nxt, cand, cand, Ω, Ω, bad_dep h]

/-! ### 单调性 -/

lemma AB_mono {E E' : Finset A.C} (h : E ⊆ E') {σ : A.C → Yc} {Q : Blk} (hQ : A.AB E σ Q) : A.AB E' σ Q :=
  ⟨hQ.1, hQ.2.1, fun c hc hi => ⟨h (hQ.2.2.1 c hc hi).1, (hQ.2.2.1 c hc hi).2⟩, hQ.2.2.2⟩

lemma bad_mono {E E' : Finset A.C} (h : E ⊆ E') {σ : A.C → Yc} {j : ℕ} {a : Pos} (hb : A.bad E σ j a) : A.bad E' σ j a := by
  rcases hb with h1 | ⟨c, hc, h1⟩ | ⟨Q, hQ, h1⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨c, h hc, h1⟩)
  · exact Or.inr (Or.inr ⟨Q, AB_mono h hQ, h1⟩)

lemma Lp : 0 < A.L := A.odd.pos

lemma Ω_anti {E E' : Finset A.C} (h : E ⊆ E') (σ : A.C → Yc) (j : ℕ) : A.Ω E' σ j ⊆ A.Ω E σ j :=
  anti Lp (fun _ _ => bad_mono h) j

lemma Ex_mono {E E' : Finset A.C} (h : E ⊆ E') {σ : A.C → Yc} {c : Blk} (hc : A.Ex (A.Ω E σ) c) : A.Ex (A.Ω E' σ) c := by
  obtain ⟨b, h1, h2⟩ := hc
  exact ⟨b, h1, fun h3 => h2 (Ω_anti h σ _ h3)⟩

lemma lev_Ω (E : Finset A.C) (σ : A.C → Yc) : Levels A.L (A.Ω E σ) := levels A.odd A.large

/-! ### 可测性 -/

lemma AB_meas (E : Finset A.C) (Q : Blk) : MeasurableSet {σ | A.AB E σ Q} := by
  have : {σ | A.AB E σ Q} = {_σ | Q ∈ A.Qs} ∩ ({_σ | ¬ A.sb Q.lev Q.pos} ∩
      ((⋂ c : A.C, {σ | Q.lev ≤ c.1.lev → A.Infl c.1 Q → c ∈ E ∧ A.p c.1 (σ c) + Q.lev ≤ c.1.lev}) ∩ {σ | A.Amp Q σ})) := by
    ext σ; simp [AB]
  rw [this]
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.iInter fun c => ?_).inter (A.Amp_meas Q)))
  by_cases h1 : Q.lev ≤ c.1.lev ∧ A.Infl c.1 Q ∧ c ∈ E
  · have h2 : {σ : A.C → Yc | Q.lev ≤ c.1.lev → A.Infl c.1 Q → c ∈ E ∧ A.p c.1 (σ c) + Q.lev ≤ c.1.lev} =
        ⋃ n : ℕ, {_σ | n + Q.lev ≤ c.1.lev} ∩ (fun σ : A.C → Yc => σ c) ⁻¹' {y | A.p c.1 y = n} := by
      ext σ; simp [h1.1, h1.2.1, h1.2.2]
    rw [h2]
    exact MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter (measurable_pi_apply c (A.p_meas _ n))
  · have h2 : {σ : A.C → Yc | Q.lev ≤ c.1.lev → A.Infl c.1 Q → c ∈ E ∧ A.p c.1 (σ c) + Q.lev ≤ c.1.lev} =
        {_σ | Q.lev ≤ c.1.lev → ¬ A.Infl c.1 Q} := by
      ext σ
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h3 h4 h5; exact h1 ⟨h4, h5, (h3 h4 h5).1⟩
      · intro h3 h4 h5; exact absurd h5 (h3 h4)
    rw [h2]; exact MeasurableSet.const _

lemma bad_meas (E : Finset A.C) (j : ℕ) (a : Pos) : MeasurableSet {σ | A.bad E σ j a} := by
  have : {σ | A.bad E σ j a} = {_σ | A.sb j a} ∪
      ((⋃ c ∈ E, ⋃ n : ℕ, {_σ | 1 ≤ n ∧ max 1 (c.1.lev + 1 - n) ≤ j ∧ A.NN c.1 ⟨j, a⟩} ∩
        (fun σ : A.C → Yc => σ c) ⁻¹' {y | A.p c.1 y = n}) ∪
        ⋃ Q ∈ A.Qs, {σ | A.AB E σ Q} ∩ {_σ | Q.lev ≤ j ∧ Sub A.L Q ⟨j, a⟩}) := by
    ext σ
    simp only [bad, m, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, exists_prop]
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · refine exists_congr fun c => and_congr_right fun _ => ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
      rintro ⟨n, h, rfl⟩; exact h
    · exact ⟨fun ⟨Q, h1, h2⟩ => ⟨Q, h1.1, h1, h2⟩, fun ⟨Q, _, h1, h2⟩ => ⟨Q, h1, h2⟩⟩
  rw [this]
  refine (MeasurableSet.const _).union (MeasurableSet.union ?_ ?_)
  · exact Finset.measurableSet_biUnion _ fun c _ => MeasurableSet.iUnion fun n =>
      (MeasurableSet.const _).inter (measurable_pi_apply c (A.p_meas _ n))
  · exact Finset.measurableSet_biUnion _ fun Q _ => (AB_meas E Q).inter (MeasurableSet.const _)

lemma Ω_meas (E : Finset A.C) : ∀ (j : ℕ) (a : Pos), MeasurableSet {σ | a ∈ A.Ω E σ j}
  | 0, a => by simp only [Ω, Om]; exact MeasurableSet.const _
  | j + 1, a => by
    have : {σ | a ∈ A.Ω E σ (j + 1)} = {_σ | j + 1 ≤ A.J} ∩ ({σ | A.bad E σ (j + 1) a}ᶜ ∩
        ⋂ b : Pos, {σ | (∀ i, |b i - A.L * a i| ≤ 10 * A.L) → b ∈ A.Ω E σ j}) := by
      ext σ; simp only [Ω, Set.mem_ofPred_eq, mem_Om_succ Lp, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter]
    rw [this]
    refine (MeasurableSet.const _).inter ((bad_meas E _ a).compl.inter (MeasurableSet.iInter fun b => ?_))
    by_cases h : ∀ i, |b i - A.L * a i| ≤ 10 * A.L
    · simp only [h, true_implies, implies_true]; exact Ω_meas E j b
    · simp only [h, false_implies, Set.ofPred_true]; exact MeasurableSet.univ

lemma nxt_meas (E : Finset A.C) (o : Option A.C) : MeasurableSet {σ | A.nxt E σ = o} := by
  have h1 : ∀ S, MeasurableSet {σ | A.cand E σ = S} := fun S => by
    have : {σ | A.cand E σ = S} = ⋂ c : A.C, {σ | (c ∉ E ∧ A.Ex (A.Ω E σ) c.1) ↔ c ∈ S} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_cand]
    rw [this]
    refine MeasurableSet.iInter fun c => ?_
    have h2 : MeasurableSet {σ | A.Ex (A.Ω E σ) c.1} := by
      have : {σ | A.Ex (A.Ω E σ) c.1} = ⋃ b : Pos, {_σ | ∀ k, |b k - c.1.pos k| ≤ A.r + 1} ∩ {σ | par A.L b ∈ A.Ω E σ (c.1.lev + 1)}ᶜ := by
        ext σ; simp [Ex]
      rw [this]
      exact MeasurableSet.iUnion fun b => (MeasurableSet.const _).inter (Ω_meas E _ _).compl
    have h3 : MeasurableSet {σ | c ∉ E ∧ A.Ex (A.Ω E σ) c.1} := (MeasurableSet.const (c ∉ E)).inter h2
    by_cases h4 : c ∈ S
    · simpa only [h4, iff_true] using h3
    · simp only [h4, iff_false]; exact h3.compl
  have h2 : {σ | A.nxt E σ = o} = ⋃ S : Finset A.C, {_σ | A.pick S = o} ∩ {σ | A.cand E σ = S} := by
    ext σ
    simp only [nxt, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨S, h, rfl⟩; exact h⟩
  rw [h2]
  exact MeasurableSet.iUnion fun S => (MeasurableSet.const _).inter (h1 S)

/-! ### 停止时的结论：引理 15.3 -/

variable {S : Strat A.C}

/-- 停止时已揭示的胞腔。 -/
noncomputable def Ef (S : Strat A.C) (σ : A.C → Yc) : Finset A.C := S.finA σ (Fintype.card A.C) ∅

/-- 揭示 `c` 之前已揭示的胞腔。 -/
noncomputable def pre (S : Strat A.C) (σ : A.C → Yc) (c : A.C) : Finset A.C := S.preA σ c (Fintype.card A.C) ∅

/-- 停止时的水平族。 -/
noncomputable def Ωf (S : Strat A.C) (σ : A.C → Yc) : ℕ → Finset Pos := A.Ω (Ef S σ) σ

variable (hS : S.nxt = A.nxt) {σ : A.C → Yc}

include hS

lemma stop_all {c : A.C} (h : A.Ex (Ωf S σ) c.1) : c ∈ Ef S σ := by
  have h1 := finA_stop (S := S) (σ := σ) (Fintype.card A.C) ∅ (by simp)
  rw [hS] at h1
  have h2 := pick_none h1
  by_contra h3
  exact (Finset.eq_empty_iff_forall_notMem.1 h2 c) (mem_cand.2 ⟨h3, h⟩)

lemma pre_spec {c : A.C} (h : c ∈ Ef S σ) : c ∉ pre S σ c ∧ A.Ex (A.Ω (pre S σ c) σ) c.1 ∧
    ∀ d : A.C, d ∉ pre S σ c → A.Ex (A.Ω (pre S σ c) σ) d.1 → d.1.lev ≤ c.1.lev := by
  obtain ⟨_, _, h3⟩ := preA_new (S := S) (σ := σ) (Fintype.card A.C) ∅ h (Finset.notMem_empty _)
  rw [hS] at h3
  obtain ⟨h4, h5⟩ := pick_some h3
  obtain ⟨h6, h7⟩ := mem_cand.1 h4
  exact ⟨h6, h7, fun d h8 h9 => h5 d (mem_cand.2 ⟨h8, h9⟩)⟩

omit hS in
lemma preA_sub_fin (c : A.C) : ∀ (n : ℕ) (E : Finset A.C), S.preA σ c n E ⊆ S.finA σ n E
  | 0, _ => Finset.Subset.refl _
  | n + 1, E => by
    rcases h : S.nxt E σ with _ | d
    · simp [Strat.preA, Strat.finA, h]
    · rw [finA_some h]
      by_cases hc : c = d
      · subst hc; rw [preA_some_self h]; exact (Finset.subset_insert _ _).trans (sub_finA _ _)
      · rw [preA_some_ne h hc]; exact preA_sub_fin c n _

omit hS in
/-- 先揭示的胞腔，它的历史更短。 -/
lemma preA_chain {c d : A.C} : ∀ (n : ℕ) (E : Finset A.C), c ∉ E → d ∉ E → c ∈ S.finA σ n E → d ∈ S.finA σ n E →
    d ∈ S.preA σ c n E → S.preA σ d n E ⊆ S.preA σ c n E ∧ c ∉ S.preA σ d n E
  | 0, E, hc, _, h1, _, _ => absurd h1 hc
  | n + 1, E, hc, hd, h1, h2, h3 => by
    rcases h : S.nxt E σ with _ | e
    · rw [finA_none h] at h1; exact absurd h1 hc
    · by_cases hce : c = e
      · subst hce; rw [preA_some_self h] at h3; exact absurd h3 hd
      · rw [preA_some_ne h hce] at h3 ⊢
        by_cases hde : d = e
        · subst hde; rw [preA_some_self h]
          refine ⟨(Finset.subset_insert d _).trans ?_, hc⟩
          rw [finA_some h] at h1
          exact (preA_new n _ h1 (by simp [hce, hc])).1
        · rw [preA_some_ne h hde]
          rw [finA_some h] at h1 h2
          exact preA_chain n _ (by simp [hce, hc]) (by simp [hde, hd]) h1 h2 h3

omit hS in
lemma pre_sub (c : A.C) : pre S σ c ⊆ Ef S σ := preA_sub_fin c _ _

/-- 已揭示的胞腔对最终的水平族是外露的。 -/
lemma fin_ex {c : A.C} (h : c ∈ Ef S σ) : A.Ex (Ωf S σ) c.1 := Ex_mono (pre_sub c) (pre_spec hS h).2.1

/-- **引理 15.3 (a)**：揭示层 `i` 的胞腔 `c` 时，层 `< i` 的已揭示胞腔都在远处。 -/
theorem lemma_15_3_a {c d : A.C} (hc : c ∈ Ef S σ) (hd : d ∈ pre S σ c) (hl : d.1.lev < c.1.lev) :
    ∃ k, 7 * (A.L : ℤ) ^ (c.1.lev + 1) < |ctr A.L d.1 k - ctr A.L c.1 k| := by
  have hd' : d ∈ Ef S σ := pre_sub c hd
  obtain ⟨h1, h2⟩ := preA_chain (S := S) (σ := σ) (c := c) (d := d) (Fintype.card A.C) ∅ (Finset.notMem_empty _)
    (Finset.notMem_empty _) hc hd' hd
  obtain ⟨_, h4, h5⟩ := pre_spec hS hd'
  -- `c` 当时没有外露
  have h6 : ¬ A.Ex (A.Ω (pre S σ d) σ) c.1 := fun h => by have := h5 c h2 h; omega
  have h7 : par A.L c.1.pos ∈ A.Ω (pre S σ d) σ (c.1.lev + 1) := by
    by_contra h; exact h6 ⟨c.1.pos, fun k => by simp; positivity, h⟩
  obtain ⟨b, h8, h9⟩ := h4
  by_contra hcon
  push Not at hcon
  refine h9 ?_
  obtain ⟨e, he⟩ : ∃ e, c.1.lev + 1 = (d.1.lev + 1) + e + 1 := ⟨c.1.lev - d.1.lev - 1, by omega⟩
  rw [he] at h7
  refine deep (J := A.J) (Bx := A.Bx) (bad := A.bad (pre S σ d) σ) A.odd A.large e h7 (par A.L b) fun k => ?_
  rw [← he]
  have hLz : (180 : ℤ) ≤ A.L := by exact_mod_cast A.large
  have hq : (0 : ℤ) < (A.L : ℤ) ^ d.1.lev := by positivity
  have hq2 : (A.L : ℤ) ^ (d.1.lev + 1) ≤ (A.L : ℤ) ^ (c.1.lev + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have u1 : 2 * |ctr A.L ⟨d.1.lev, b⟩ k - ctr A.L ⟨d.1.lev + 1, par A.L b⟩ k| ≤ (A.L : ℤ) ^ (d.1.lev + 1) := by
    have h10 := sub_up A.odd (⟨d.1.lev, b⟩ : Blk) k
    have h11 := side_pos A.odd.pos (⟨d.1.lev, b⟩ : Blk)
    simp only [up, side] at h10 h11 ⊢
    linarith
  have u2 : 2 * |ctr A.L c.1 k - ctr A.L ⟨c.1.lev + 1, par A.L c.1.pos⟩ k| ≤ (A.L : ℤ) ^ (c.1.lev + 1) := by
    have h10 := sub_up A.odd c.1 k
    have h11 := side_pos A.odd.pos c.1
    simp only [up, side] at h10 h11 ⊢
    linarith
  have u3 : 2 * |ctr A.L ⟨d.1.lev, b⟩ k - ctr A.L d.1 k| ≤ (A.L : ℤ) ^ (d.1.lev + 1) := by
    have : ctr A.L ⟨d.1.lev, b⟩ k - ctr A.L d.1 k = (A.L : ℤ) ^ d.1.lev * (b k - d.1.pos k) := by simp only [ctr]; ring
    rw [this, abs_mul, abs_of_pos hq, pow_succ]
    have h10 := h8 k
    have h11 : (2 * A.r + 4 : ℤ) ≤ A.L := by exact_mod_cast A.r_le
    nlinarith
  have u4 := hcon k
  have t1 := abs_sub_le (ctr A.L ⟨d.1.lev + 1, par A.L b⟩ k) (ctr A.L ⟨d.1.lev, b⟩ k) (ctr A.L ⟨c.1.lev + 1, par A.L c.1.pos⟩ k)
  have t2 := abs_sub_le (ctr A.L ⟨d.1.lev, b⟩ k) (ctr A.L d.1 k) (ctr A.L ⟨c.1.lev + 1, par A.L c.1.pos⟩ k)
  have t3 := abs_sub_le (ctr A.L d.1 k) (ctr A.L c.1 k) (ctr A.L ⟨c.1.lev + 1, par A.L c.1.pos⟩ k)
  rw [abs_sub_comm (ctr A.L ⟨d.1.lev + 1, par A.L b⟩ k) (ctr A.L ⟨d.1.lev, b⟩ k)] at t1
  have hq3 : (0 : ℤ) < (A.L : ℤ) ^ (d.1.lev + 1) := by positivity
  linarith

/-! ### 停止时终块上的结论：引理 15.3 (b) -/

omit hS in
/-- 终块：第 `k` 层的块在 `Ω_k` 中，不含于 `Ω_{k+1}`。 -/
def Fin' (Om : ℕ → Finset Pos) (L : ℕ) (Q : Blk) : Prop := Q.pos ∈ Om Q.lev ∧ par L Q.pos ∉ Om (Q.lev + 1)

omit hS in
/-- 祖先。 -/
lemma anc (Om : ℕ → Finset Pos) (h : Levels A.L Om) {Q : Blk} (hQ : par A.L Q.pos ∉ Om (Q.lev + 1)) (d : ℕ) :
    ∃ y : Blk, y.lev = Q.lev + d ∧ Sub A.L Q y ∧ par A.L y.pos ∉ Om (y.lev + 1) := by
  obtain ⟨h1, h2⟩ := iter_up h Q d
  refine ⟨_, h1, h2, fun h3 => hQ (descend h Q d ?_)⟩
  rw [Function.iterate_succ_apply']
  rw [h1] at h3
  exact h3

/-- 影响终块 `Q` 的、层 `≥ k` 的胞腔都已揭示。 -/
theorem infl_mem {Q : Blk} (hQ : par A.L Q.pos ∉ Ωf S σ (Q.lev + 1)) {c : A.C} (hl : Q.lev ≤ c.1.lev) (hi : A.Infl c.1 Q) :
    c ∈ Ef S σ := by
  obtain ⟨y, h1, h2, h3⟩ := anc (A := A) (Ωf S σ) (lev_Ω _ σ) hQ (c.1.lev - Q.lev)
  have h4 : y.lev = c.1.lev := by omega
  refine stop_all hS ⟨y.pos, fun k => ?_, by rw [← h4]; exact h3⟩
  have hq : (0 : ℤ) < (A.L : ℤ) ^ c.1.lev := side_pos A.odd.pos c.1
  have h5 := h2 k
  have h6 := hi k
  have h7 := abs_sub_le (ctr A.L y k) (ctr A.L Q k) (ctr A.L c.1 k)
  rw [abs_sub_comm (ctr A.L y k) (ctr A.L Q k), abs_sub_comm (ctr A.L Q k) (ctr A.L c.1 k)] at h7
  have e1 : ctr A.L y k - ctr A.L c.1 k = (A.L : ℤ) ^ c.1.lev * (y.pos k - c.1.pos k) := by simp only [ctr, h4]; ring
  have e2 : side A.L y = (A.L : ℤ) ^ c.1.lev := by rw [side, h4]
  have e3 : side A.L c.1 = (A.L : ℤ) ^ c.1.lev := rfl
  rw [e1, abs_mul, abs_of_pos hq] at h7
  rw [e2] at h5; rw [e3] at h6
  by_contra hc; push Not at hc
  nlinarith

omit hS in
lemma infl_NN {c Q : Blk} (h : A.Infl c Q) : A.NN c Q := fun k => by
  have h1 := h k
  have h2 := side_pos A.odd.pos c
  have h3 : (2 * A.r + 4 : ℤ) ≤ A.L := by exact_mod_cast A.r_le
  nlinarith

omit hS in
lemma Fin'.ntbad {E : Finset A.C} {Q : Blk} (hQ : Q.pos ∈ A.Ω E σ Q.lev) (hl : 1 ≤ Q.lev) : ¬ A.bad E σ Q.lev Q.pos :=
  not_bad A.odd.pos hl hQ

omit hS in
/-- 影响第 `k ≥ 1` 层终块的已揭示胞腔，不正则的程度 `≤ i - k`（`i ≥ k`）；层 `k - 1` 的正则。 -/
theorem infl_reg {E : Finset A.C} {Q : Blk} (hQ : Q.pos ∈ A.Ω E σ Q.lev) (hk : 1 ≤ Q.lev) {c : A.C} (hc : c ∈ E) (hi : A.Infl c.1 Q)
    (hl : Q.lev ≤ c.1.lev + 1) : A.p c.1 (σ c) + Q.lev ≤ max c.1.lev Q.lev := by
  by_contra h
  have h1 : max c.1.lev Q.lev < A.p c.1 (σ c) + Q.lev := not_le.1 h
  have h2 := le_max_left c.1.lev Q.lev
  have h3 := le_max_right c.1.lev Q.lev
  refine Fin'.ntbad hQ hk (Or.inr (Or.inl ⟨c, hc, by omega, ?_, infl_NN hi⟩))
  simp only [m]
  omega

/-- 层 `≤ k - 2` 的、影响 `Q` 的胞腔都没有揭示。 -/
theorem infl_far {Q : Blk} (hQ : Q.pos ∈ Ωf S σ Q.lev) {c : A.C} (hc : c ∈ Ef S σ) (hi : A.Infl c.1 Q) :
    Q.lev ≤ c.1.lev + 1 := by
  by_contra h
  push Not at h
  obtain ⟨b, h1, h2⟩ := fin_ex hS hc
  obtain ⟨e, he⟩ : ∃ e, Q.lev = (c.1.lev + 1) + e + 1 := ⟨Q.lev - c.1.lev - 2, by omega⟩
  refine h2 ?_
  have hQ' : Q.pos ∈ Om A.L A.J A.Bx (A.bad (Ef S σ) σ) ((c.1.lev + 1) + e + 1) := by rw [← he]; exact hQ
  refine deep A.odd A.large e hQ' (par A.L b) fun k => ?_
  have e0 : ctr A.L ⟨c.1.lev + 1 + e + 1, Q.pos⟩ k = ctr A.L Q k := by simp only [ctr, he]
  rw [e0, ← he]
  have hLz : (180 : ℤ) ≤ A.L := by exact_mod_cast A.large
  have hq : (0 : ℤ) < (A.L : ℤ) ^ c.1.lev := by positivity
  have hq2 : (A.L : ℤ) ^ (c.1.lev + 1) ≤ (A.L : ℤ) ^ Q.lev := pow_le_pow_right₀ (by linarith) (by omega)
  have u1 : 2 * |ctr A.L ⟨c.1.lev, b⟩ k - ctr A.L ⟨c.1.lev + 1, par A.L b⟩ k| ≤ (A.L : ℤ) ^ (c.1.lev + 1) := by
    have h10 := sub_up A.odd (⟨c.1.lev, b⟩ : Blk) k
    have h11 := side_pos A.odd.pos (⟨c.1.lev, b⟩ : Blk)
    simp only [up, side] at h10 h11 ⊢
    linarith
  have h11 : (2 * A.r + 4 : ℤ) ≤ A.L := by exact_mod_cast A.r_le
  have u3 : 2 * |ctr A.L ⟨c.1.lev, b⟩ k - ctr A.L c.1 k| ≤ (A.L : ℤ) ^ (c.1.lev + 1) := by
    have : ctr A.L ⟨c.1.lev, b⟩ k - ctr A.L c.1 k = (A.L : ℤ) ^ c.1.lev * (b k - c.1.pos k) := by simp only [ctr]; ring
    rw [this, abs_mul, abs_of_pos hq, pow_succ]
    have h10 := h1 k
    nlinarith
  have u4 := hi k
  have u5 : (2 * (A.r : ℤ) + 1) * side A.L c.1 ≤ (A.L : ℤ) ^ (c.1.lev + 1) := by
    have : side A.L c.1 = (A.L : ℤ) ^ c.1.lev := rfl
    rw [this, pow_succ]; nlinarith
  have u6 : side A.L Q = (A.L : ℤ) ^ Q.lev := rfl
  have t1 := abs_sub_le (ctr A.L ⟨c.1.lev + 1, par A.L b⟩ k) (ctr A.L ⟨c.1.lev, b⟩ k) (ctr A.L Q k)
  have t2 := abs_sub_le (ctr A.L ⟨c.1.lev, b⟩ k) (ctr A.L c.1 k) (ctr A.L Q k)
  rw [abs_sub_comm (ctr A.L ⟨c.1.lev + 1, par A.L b⟩ k) (ctr A.L ⟨c.1.lev, b⟩ k)] at t1
  have hq3 : (0 : ℤ) < (A.L : ℤ) ^ (c.1.lev + 1) := by positivity
  linarith

/-- 第 `k ≥ 1` 层的终块上幅度不大。 -/
theorem fin_amp {Q : Blk} (hQ : Fin' (Ωf S σ) A.L Q) (hk : 1 ≤ Q.lev) (hQs : Q ∈ A.Qs) : ¬ A.Amp Q σ := fun hA => by
  have h1 := Fin'.ntbad hQ.1 hk
  refine h1 (Or.inr (Or.inr ⟨Q, ⟨hQs, fun h => h1 (Or.inl h), fun c hc hi => ?_, hA⟩, le_rfl, sub_refl Q⟩))
  have h2 := infl_mem hS hQ.2 hc hi
  refine ⟨h2, ?_⟩
  have h3 := infl_reg hQ.1 hk h2 hi (by omega)
  rwa [max_eq_left hc] at h3

end

end Alg

end Reveal

end ConformalPhi4
