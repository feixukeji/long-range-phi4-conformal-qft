/-
每一层的涨落场：独立、对称的胞腔之和，有限程。

* `jensen`：去掉一部分胞腔时，凸的调节子的期望不增（文稿用 `Γ^Ω ≤ Γ_i` 与 Jensen 不等式；这里用对称性）。
* `fluct`：对胞腔的有限集 `S`，期望满足 `Reblock.Fluct`，即不接触的 `L`-块集上的泛函独立。
-/
import ConformalPhi4.SmInt

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Fld

/-- 第 `i` 层的涨落场。 -/
structure Noise {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ}
    (F : Fld 𝔽 L) (i : ℕ) where
  /-- 胞腔 -/
  C : Type
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  /-- 胞腔产生的场的支集所碰到的第 `i` 层的块 -/
  bs : C → Finset Blk
  /-- 碰到块 `b` 的胞腔 -/
  nr : Blk → Finset C
  mem_nr : ∀ b c, c ∈ nr b ↔ b ∈ bs c
  /-- 胞腔产生的场 -/
  ζ : C → Ω → 𝔽
  meas : ∀ c, Measurable (ζ c)
  indep : iIndepFun ζ P
  symm : ∀ c, P.map (fun ω => -ζ c ω) = P.map (ζ c)
  supp : ∀ c ω x, x.lev ≤ i → F.p x (ζ c ω) ≠ 0 → (up (L := L))^[i - x.lev] x ∈ bs c
  lev : ∀ c, ∀ b ∈ bs c, b.lev = i
  /-- 有限程 -/
  range : ∀ c, ∀ b ∈ bs c, ∀ b' ∈ bs c, Tch L (up (L := L) b) (up (L := L) b')

attribute [instance] Noise.mΩ Noise.prob

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L} {i : ℕ}

/-- 与独立、对称的变量相加时，凸函数的指数的期望不减。 -/
lemma sym_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W Y : Ω → 𝔽} {q : 𝔽 → ℝ} (hq : Measurable q) (hmid : ∀ w y, 2 * q w ≤ q (w + y) + q (w - y))
    (hmW : Measurable W) (hmY : Measurable Y) (hind : IndepFun W Y P)
    (hs : P.map (fun ω => -Y ω) = P.map Y)
    (hI : Integrable (fun ω => Real.exp (q (W ω + Y ω))) P) :
    Integrable (fun ω => Real.exp (q (W ω))) P ∧
      ∫ ω, Real.exp (q (W ω)) ∂P ≤ ∫ ω, Real.exp (q (W ω + Y ω)) ∂P := by
  have hmY' : Measurable fun ω => -Y ω := hmY.neg
  have hind' : IndepFun W (fun ω => -Y ω) P := hind.comp measurable_id measurable_neg
  have hlaw : P.map (fun ω => (W ω, -Y ω)) = P.map fun ω => (W ω, Y ω) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hmW.aemeasurable hmY.aemeasurable).1 hind,
      (indepFun_iff_map_prod_eq_prod_map_map hmW.aemeasurable hmY'.aemeasurable).1 hind', hs]
  set g : 𝔽 × 𝔽 → ℝ := fun r => Real.exp (q (r.1 + r.2)) with hg
  have hmg : Measurable g := (hq.comp (measurable_fst.add measurable_snd)).exp
  have hI1 : Integrable (fun ω => g (W ω, Y ω)) P := hI
  have hI2 : Integrable (fun ω => g (W ω, -Y ω)) P := by
    have h1 : Integrable g (P.map fun ω => (W ω, Y ω)) :=
      (integrable_map_measure hmg.aestronglyMeasurable (hmW.prodMk hmY).aemeasurable).2 hI1
    rw [← hlaw] at h1
    exact (integrable_map_measure hmg.aestronglyMeasurable (hmW.prodMk hmY').aemeasurable).1 h1
  have heq : ∫ ω, g (W ω, -Y ω) ∂P = ∫ ω, g (W ω, Y ω) ∂P := by
    rw [← integral_map (hmW.prodMk hmY').aemeasurable hmg.aestronglyMeasurable, hlaw,
      integral_map (hmW.prodMk hmY).aemeasurable hmg.aestronglyMeasurable]
  have hpt : ∀ ω, Real.exp (q (W ω)) ≤ (g (W ω, Y ω) + g (W ω, -Y ω)) / 2 := by
    intro ω
    have h1 := hmid (W ω) (Y ω)
    simp only [hg, ← sub_eq_add_neg]
    generalize q (W ω + Y ω) = u at *
    generalize q (W ω - Y ω) = v at *
    have h2 : Real.exp (q (W ω)) ≤ Real.exp (u / 2) * Real.exp (v / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add, add_halves]
    have h4 : Real.exp v = Real.exp (v / 2) * Real.exp (v / 2) := by
      rw [← Real.exp_add, add_halves]
    rw [h3, h4]
    nlinarith [sq_nonneg (Real.exp (u / 2) - Real.exp (v / 2))]
  have hdom : Integrable (fun ω => (g (W ω, Y ω) + g (W ω, -Y ω)) / 2) P := (hI1.add hI2).div_const 2
  have hI0 : Integrable (fun ω => Real.exp (q (W ω))) P :=
    hdom.mono' (hq.comp hmW).exp.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  refine ⟨hI0, (integral_mono hI0 hdom hpt).trans (le_of_eq ?_)⟩
  rw [integral_div, integral_add hI1 hI2, heq]
  simp only [hg]; ring

namespace Noise

variable (N : Noise F i)

/-- 胞腔集 `S` 产生的场。 -/
noncomputable def fs (S : Finset N.C) (ω : N.Ω) : 𝔽 := ∑ c ∈ S, N.ζ c ω

lemma fs_meas (S : Finset N.C) : Measurable (N.fs S) := Finset.measurable_sum _ fun c _ => N.meas c

lemma p_fs {S : Finset N.C} {ω : N.Ω} {x : Blk} (h : ∀ c ∈ S, F.p x (N.ζ c ω) = 0) :
    F.p x (N.fs S ω) = 0 := by
  refine le_antisymm ?_ (apply_nonneg _ _)
  unfold fs
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih =>
    rw [sum_insert hc]
    refine (map_add_le_add _ _ _).trans ?_
    rw [h c (mem_insert_self _ _), zero_add]
    exact ih fun c' hc' => h c' (mem_insert_of_mem hc')

/-- 只有碰到 `X` 的胞腔对 `X` 上的场有贡献。 -/
lemma fs_filter {S : Finset N.C} {ω : N.Ω} {x : Blk} (p : N.C → Prop) [DecidablePred p]
    (h : ∀ c ∈ S, F.p x (N.ζ c ω) ≠ 0 → p c) :
    F.p x (N.fs S ω - N.fs (S.filter p) ω) = 0 := by
  have h1 : N.fs S ω - N.fs (S.filter p) ω = N.fs (S.filter fun c => ¬ p c) ω := by
    rw [fs, fs, fs, sub_eq_iff_eq_add', sum_filter_add_sum_filter_not]
  rw [h1]
  refine N.p_fs fun c hc => ?_
  obtain ⟨h2, h3⟩ := mem_filter.1 hc
  by_contra h4
  exact h3 (h c h2 h4)

lemma supp_lev {c : N.C} {ω : N.Ω} {x : Blk} (hx : x.lev = i) (h : F.p x (N.ζ c ω) ≠ 0) :
    x ∈ N.bs c := by
  have := N.supp c ω x hx.le h
  rwa [hx, Nat.sub_self] at this

/-! ### 对称化代替 Jensen 不等式 -/

lemma jensen_one {S : Finset N.C} {c : N.C} (hc : c ∉ S) (X : Finset Blk) (φ : 𝔽)
    (hI : Integrable (fun ω => Real.exp (F.E X (N.fs (insert c S) ω) φ)) N.P) :
    Integrable (fun ω => Real.exp (F.E X (N.fs S ω) φ)) N.P ∧
      ∫ ω, Real.exp (F.E X (N.fs S ω) φ) ∂N.P ≤
        ∫ ω, Real.exp (F.E X (N.fs (insert c S) ω) φ) ∂N.P := by
  have hins : N.fs (insert c S) = fun ω => N.fs S ω + N.ζ c ω := by
    funext ω; rw [fs, sum_insert hc, add_comm]; rfl
  have hind : IndepFun (N.fs S) (N.ζ c) N.P := by
    have h1 := N.indep.indepFun_finsetSum_of_notMem N.meas hc
    have h2 : (∑ j ∈ S, N.ζ j) = N.fs S := by funext ω; rw [fs, Finset.sum_apply]
    rwa [h2] at h1
  rw [hins] at hI ⊢
  exact sym_avg (q := fun ζ => F.E X ζ φ) (E_meas_left (F := F) X φ)
    (fun w y => E_mid X w y φ) (N.fs_meas S) (N.meas c) hind (N.symm c) hI

/-- 去掉一部分胞腔时期望不增。 -/
theorem jensen {S : Finset N.C} (D : Finset N.C) (X : Finset Blk) (φ : 𝔽)
    (hI : Integrable (fun ω => Real.exp (F.E X (N.fs (S ∪ D) ω) φ)) N.P) :
    Integrable (fun ω => Real.exp (F.E X (N.fs S ω) φ)) N.P ∧
      ∫ ω, Real.exp (F.E X (N.fs S ω) φ) ∂N.P ≤ ∫ ω, Real.exp (F.E X (N.fs (S ∪ D) ω) φ) ∂N.P := by
  induction D using Finset.induction_on with
  | empty => rw [union_empty] at hI ⊢; exact ⟨hI, le_rfl⟩
  | insert c D hc ih =>
    by_cases h1 : c ∈ S ∪ D
    · have h2 : S ∪ insert c D = S ∪ D := by rw [union_insert, insert_eq_of_mem h1]
      rw [h2] at hI ⊢; exact ih hI
    · rw [union_insert] at hI ⊢
      obtain ⟨h2, h3⟩ := N.jensen_one h1 X φ hI
      obtain ⟨h4, h5⟩ := ih h2
      exact ⟨h4, h5.trans h3⟩

/-- 附录 B 的 B1（对第 `i` 层的块集 `X`，涨落场取碰到 `X` 的一切胞腔），`c X φ` 是右边。 -/
def RegBound (c : Finset Blk → 𝔽 → ℝ) : Prop :=
  ∀ X, (∀ x ∈ X, x.lev = i) → ∀ φ,
    Integrable (fun ω => ∏ x ∈ X, F.Gh x (N.fs (X.biUnion N.nr) ω) φ) N.P ∧
      ∫ ω, ∏ x ∈ X, F.Gh x (N.fs (X.biUnion N.nr) ω) φ ∂N.P ≤ c X φ

/-- 对任意胞腔集成立。 -/
theorem RegBound.all {c : Finset Blk → 𝔽 → ℝ} (h : N.RegBound c) (S : Finset N.C) {X : Finset Blk}
    (hX : ∀ x ∈ X, x.lev = i) (φ : 𝔽) :
    Integrable (fun ω => Real.exp (F.E X (N.fs S ω) φ)) N.P ∧
      ∫ ω, Real.exp (F.E X (N.fs S ω) φ) ∂N.P ≤ c X φ := by
  obtain ⟨h1, h2⟩ := h X hX φ
  simp only [prod_Gh] at h1 h2
  set S' := S.filter (fun c => c ∈ X.biUnion N.nr) with hS'
  have h3 : ∀ ω, F.E X (N.fs S ω) φ = F.E X (N.fs S' ω) φ := fun ω =>
    E_loc (fun x hx => N.fs_filter _ fun c _ hc =>
      mem_biUnion.2 ⟨x, hx, (N.mem_nr x c).2 (N.supp_lev (hX x hx) hc)⟩) φ
  have h4 : S' ∪ X.biUnion N.nr = X.biUnion N.nr :=
    union_eq_right.2 fun c hc => (mem_filter.1 hc).2
  simp only [h3]
  obtain ⟨h5, h6⟩ := N.jensen (S := S') (X.biUnion N.nr) X φ (by rw [h4]; exact h1)
  rw [h4] at h6
  exact ⟨h5, h6.trans h2⟩

/-! ### 独立性 -/

/-- `S` 中碰到 `L`-块集 `Z` 的胞腔。 -/
noncomputable def meet (S : Finset N.C) (Z : Finset Blk) : Finset N.C :=
  S.filter fun c => ∃ b ∈ N.bs c, up (L := L) b ∈ Z

/-- 只依赖碰到 `Z` 的胞腔的可测函数。 -/
def Loc (S : Finset N.C) (Z : Finset Blk) : Subring (N.Ω → ℝ) where
  carrier := {a | ∃ g : ((c : N.meet S Z) → 𝔽) → ℝ, Measurable g ∧ a = fun ω => g fun c => N.ζ c ω}
  mul_mem' := by
    rintro a b ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    exact ⟨fun u => g u * g' u, hg.mul hg', rfl⟩
  one_mem' := ⟨fun _ => 1, measurable_const, rfl⟩
  add_mem' := by
    rintro a b ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    exact ⟨fun u => g u + g' u, hg.add hg', rfl⟩
  zero_mem' := ⟨fun _ => 0, measurable_const, rfl⟩
  neg_mem' := by
    rintro a ⟨g, hg, rfl⟩
    exact ⟨fun u => -g u, hg.neg, rfl⟩

lemma meet_mono (S : Finset N.C) {Z Z' : Finset Blk} (h : Z ⊆ Z') : N.meet S Z ⊆ N.meet S Z' := by
  intro c hc
  obtain ⟨h1, b, hb, h2⟩ := mem_filter.1 hc
  exact mem_filter.2 ⟨h1, b, hb, h h2⟩

/-- **涨落积分满足 `Reblock.Fluct`。** -/
theorem fluct (S : Finset N.C) : Fluct (R := N.Ω → ℝ) (R' := ℝ) (Tch L) (Pi.constRingHom N.Ω ℝ)
    (fun a => ∫ ω, a ω ∂N.P) (fun a => Integrable a N.P) (N.Loc S) where
  const := fun a b => by
    show ∫ ω, a * b ω ∂N.P = a * ∫ ω, b ω ∂N.P
    exact integral_const_mul _ _
  one := by show ∫ _ω, (1 : ℝ) ∂N.P = 1; simp
  int_zero := integrable_zero _ _ _
  int_add := fun h1 h2 => h1.add h2
  int_const := fun a {b} h => by
    show Integrable (fun ω => a * b ω) N.P
    exact h.const_mul a
  add := fun h1 h2 => integral_add h1 h2
  mono := by
    rintro Z Z' h a ⟨g, hg, rfl⟩
    refine ⟨fun u => g fun c => u ⟨c.1, N.meet_mono S h c.2⟩, hg.comp ?_, rfl⟩
    exact measurable_pi_lambda _ fun c => measurable_pi_apply _
  indep := by
    rintro Z Z' hap a ⟨g, hg, rfl⟩ b ⟨g', hg', rfl⟩
    have hd : Disjoint (N.meet S Z) (N.meet S Z') := by
      refine disjoint_left.2 fun c hc hc' => ?_
      obtain ⟨_, b, hb, h1⟩ := mem_filter.1 hc
      obtain ⟨_, b', hb', h2⟩ := mem_filter.1 hc'
      exact hap _ h1 _ h2 (N.range c b hb b' hb')
    have h1 := (N.indep.indepFun_finset _ _ hd N.meas).comp hg hg'
    exact h1.integral_mul_eq_mul_integral
      (hg.comp (measurable_pi_lambda _ fun c => N.meas c)).aestronglyMeasurable
      (hg'.comp (measurable_pi_lambda _ fun c => N.meas c)).aestronglyMeasurable

/-- 局部泛函在 `ζ + φ` 处的值属于 `Loc`。 -/
lemma mem_Loc (S : Finset N.C) {X Z : Finset Blk} {a : 𝔽 → ℝ} (ha : F.Nice X a) (φ : 𝔽)
    (hXZ : ∀ x ∈ X, ∀ c ∈ S, ∀ ω, F.p x (N.ζ c ω) ≠ 0 → ∃ b ∈ N.bs c, up (L := L) b ∈ Z) :
    (fun ω => a (N.fs S ω + φ)) ∈ N.Loc S Z := by
  have h0 : Measurable fun u : ((c : N.meet S Z) → 𝔽) => ∑ c, u c :=
    Finset.measurable_sum _ fun c _ => measurable_pi_apply c
  have h00 : Measurable fun u : ((c : N.meet S Z) → 𝔽) => ∑ c, u c + φ := h0.add_const φ
  refine ⟨fun u => a (∑ c, u c + φ), ha.meas.comp h00, funext fun ω => ?_⟩
  refine ha.loc _ _ fun x hx => ?_
  rw [add_sub_add_right_eq_sub]
  have h1 : ∑ c : N.meet S Z, N.ζ c ω = N.fs (N.meet S Z) ω :=
    Finset.sum_coe_sort (N.meet S Z) fun c => N.ζ c ω
  rw [h1]
  exact N.fs_filter _ fun c hc h2 => hXZ x hx c hc ω h2

end Noise

end

end Flow

end ConformalPhi4
