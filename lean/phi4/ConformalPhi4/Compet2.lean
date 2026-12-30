/-
引理 15.9：竞争者的场的精确公式 `Φ' = aΦ + bΦ^G + Err`。
-/
import ConformalPhi4.Compet

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg

lemma tst_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (K : Kr H) (v w : H) : K.tst (v + w) = K.tst v + K.tst w := by
  ext x; exact inner_add_left _ _ _

lemma tst_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (K : Kr H) (v : H) : K.tst (-v) = -K.tst v := by
  ext x; exact inner_neg_left _ _

lemma tst_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (K : Kr H) : K.tst 0 = 0 := by
  ext x; exact inner_zero_left _

lemma tst_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (K : Kr H) {ι : Type*} (s : Finset ι) (v : ι → H) :
    K.tst (∑ i ∈ s, v i) = ∑ i ∈ s, K.tst (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tst_zero K
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tst_add, ih]

lemma sm_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Sm) (x : E3) : ((∑ i ∈ s, f i : Sm) : E3 → ℝ) x = ∑ i ∈ s, (f i : E3 → ℝ) x := by
  rw [Submodule.coe_sum, Finset.sum_apply]

/-- 在 `Q_c` 上为零的函数给出零向量。 -/
lemma vec_zero (D : CD) {L : ℕ} (hL : 0 < L) (c : Blk) {f : Sm} (h : ∀ y ∈ CD.Qh L c, (f : E3 → ℝ) y = 0) : D.vec hL c f = 0 := by
  have h1 := D.vec_norm hL c f le_rfl fun y hy => by rw [h y hy, abs_zero]
  rw [mul_zero] at h1
  exact norm_le_zero_iff.1 h1

namespace Cpt

variable {A : Alg} {T : A.Sta} (X : Cpt A T)

open Classical in
section

/-- 核。 -/
noncomputable def Kc (d : Blk) : Kr CD.HW := X.D.ker A.odd.pos d

/-- **补偿的求和**：各层的向量之和给出 `f - f_m`。 -/
theorem comp_sum {E : Finset A.C} {i m : ℕ} (hm : m ≤ i - 1) {f : Sm} (hf : Cs f)
    (hE : ∀ q < m, ∀ y, (X.D.it A.L i q f : E3 → ℝ) y ≠ 0 → ∃ h : CD.cof A.L (i - (q + 1)) y ∈ A.Cl, (⟨_, h⟩ : A.C) ∈ E) :
    ∑ d ∈ E, (X.Kc d.1).tst (if d.1.lev < i ∧ i ≤ d.1.lev + m then X.D.vec A.odd.pos d.1 (X.D.it A.L i (i - (d.1.lev + 1)) f) else 0) =
      f - X.D.it A.L i m f := by
  have hL2 : 2 ≤ A.L := by have := A.large; omega
  have h1 : ∀ d ∈ E, (X.Kc d.1).tst (if d.1.lev < i ∧ i ≤ d.1.lev + m then X.D.vec A.odd.pos d.1 (X.D.it A.L i (i - (d.1.lev + 1)) f) else 0) =
      ∑ q ∈ Finset.range m, if d.1.lev = i - (q + 1) then (X.Kc d.1).tst (X.D.vec A.odd.pos d.1 (X.D.it A.L i q f)) else 0 := by
    intro d _
    split_ifs with h
    · rw [Finset.sum_eq_single (i - (d.1.lev + 1))]
      · rw [if_pos (by omega)]
      · intro q hq hne
        rw [Finset.mem_range] at hq
        rw [if_neg (by omega)]
      · intro h2; exact absurd (Finset.mem_range.2 (by omega)) h2
    · rw [tst_zero]
      refine (Finset.sum_eq_zero fun q hq => ?_).symm
      rw [Finset.mem_range] at hq
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← X.D.it_tel]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_range] at hq
  have hj : 1 ≤ i - (q + 1) := by omega
  rw [← Finset.sum_filter, X.D.alf_eq hL2 hj]
  ext x
  rw [sm_sum_apply]
  have h2 := X.D.rep hL2 hj (X.D.it_cpt (L := A.L) i hf q) ((E.filter fun d => d.1.lev = i - (q + 1)).image Subtype.val) (fun c hc => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc; exact (Finset.mem_filter.1 hd).2) (fun y hy => by
      obtain ⟨h3, h4⟩ := hE q hq y hy
      exact Finset.mem_image.2 ⟨⟨_, h3⟩, Finset.mem_filter.2 ⟨h4, rfl⟩, rfl⟩) x
  rw [← h2, Finset.sum_image fun a _ b _ h => Subtype.ext h]
  rfl

variable {S : Strat A.C} (hS : S.nxt = A.nxt) {σ : A.C → Yc}

lemma Fc_cpt (c : Blk) (ξ : Xc) : Cs (X.Fc c ξ) := HasCompactSupport.mul_left ((X.D.GG A.L c).I_cpt ξ)

lemma FQ_cpt (Q : Blk) : Cs (X.FQ Q) := by
  have h1 : Cs (X.et Q) := by
    refine HasCompactSupport.intro (isCompact_univ_pi fun k : Fin 3 => isCompact_Icc (a := (ctr A.L Q k : ℝ) - (A.L : ℝ) ^ A.J) (b := (ctr A.L Q k : ℝ) + (A.L : ℝ) ^ A.J)) fun x hx => ?_
    by_contra h
    refine hx fun k _ => ?_
    have := abs_le.1 (X.et_supp Q x h k)
    exact ⟨by linarith, by linarith⟩
  exact HasCompactSupport.mul_left (HasCompactSupport.mul_right h1)

include hS in
/-- 胞腔 `c` 的补偿。 -/
lemma comp_c {c : A.C} (hc : c ∈ Ef S σ) :
    ∑ d ∈ Ef S σ, (X.Kc d.1).tst (X.g1 d c (σ c)) = X.Fc c.1 (σ c).1 - X.D.it A.L c.1.lev (mc c (σ c)) (X.Fc c.1 (σ c).1) := by
  refine X.comp_sum (min_le_right _ _) (X.Fc_cpt _ _) fun q hq y hy => ?_
  have h1 : q < A.p c.1 (σ c) ∧ q < c.1.lev - 1 := lt_min_iff.1 hq
  have e : c.1.lev - (q + 1) + (q + 1) = c.1.lev := by omega
  exact ⟨X.src_cl e hy, X.src_rev hS hc e h1.1 hy _⟩

include hS in
/-- `Q` 的补偿。 -/
lemma comp_Q {Q : Blk} (hQ : Q ∈ T.Cs) :
    ∑ d ∈ Ef S σ, (X.Kc d.1).tst (X.g2 d Q) = X.FQ Q - X.D.it A.L (A.J + 1) (mQ T Q) (X.FQ Q) := by
  refine X.comp_sum (min_le_right _ _) (X.FQ_cpt _) fun q hq y hy => ?_
  have h1 : q < T.pQ Q ∧ q < A.J := lt_min_iff.1 hq
  have e : A.J + 1 - (q + 1) + (q + 1) = A.J + 1 := by omega
  exact ⟨X.srcQ_cl e hy, X.srcQ_rev hS hQ e h1.1 hy _⟩

include hS in
/-- 揭示 `d` 时已知的补偿就是全部补偿。 -/
lemma g1_pre {d : A.C} (hd : d ∈ Ef S σ) : ∑ c ∈ pre S σ d, X.g1 d c (σ c) = ∑ c ∈ Ef S σ, X.g1 d c (σ c) := by
  refine Finset.sum_subset (pre_sub d) fun c hc hc' => ?_
  unfold g1
  split_ifs with h
  · refine vec_zero _ _ _ fun y hy => ?_
    by_contra h2
    exact hc' (X.src_pre hS hc hd (q := c.1.lev - (d.1.lev + 1)) (by omega) h2 hy)
  · rfl

/-- 已揭示的噪声的场。 -/
noncomputable def Phi (S : Strat A.C) (σ : A.C → Yc) : Sm := X.B + ∑ c ∈ Ef S σ, X.D.Ic A.L c.1 (σ c).1

/-- 备用噪声的场。 -/
noncomputable def PhiG (S : Strat A.C) (σ : A.C → Yc) : Sm := ∑ c ∈ Ef S σ, X.D.Ic A.L c.1 (σ c).2

/-- 备用噪声的换位误差 `(b_c - b) I_c η_c`。 -/
noncomputable def Gc (c : Blk) (η : Xc) : Sm := ml (X.bc c • one1 - X.b) (X.D.Ic A.L c η)

/-- **余项。** -/
noncomputable def Er (S : Strat A.C) (σ : A.C → Yc) : Sm :=
  ∑ c ∈ Ef S σ, X.Gc c.1 (σ c).2 + ∑ c ∈ Ef S σ, X.D.it A.L c.1.lev (mc c (σ c)) (X.Fc c.1 (σ c).1) +
    ∑ Q ∈ T.Cs, X.D.it A.L (A.J + 1) (mQ T Q) (X.FQ Q)

/-- 竞争者的数据与揭示的规则一致。 -/
structure Comp (S : Strat A.C) : Prop where
  nxt : S.nxt = A.nxt
  a : ∀ c, S.a c = X.ac c.1
  b : ∀ c, S.b c = X.bc c.1
  g : ∀ E σ d, S.g E σ d = lsv (X.gv E σ d)

lemma GG_K' (d : Blk) : (X.D.GG A.L d).K = X.Kc d := X.D.GG_K A.odd.pos d

/-- 平移方向的场。 -/
lemma Ic_lsv (d : Blk) (v : CD.HW) : X.D.Ic A.L d (lsv v).c = (X.Kc d).tst v := by
  rw [← X.GG_K']; exact (X.D.GG A.L d).I_co v

lemma lsv_mem (d : Blk) (v : CD.HW) : (lsv v).c ∈ (X.D.GG A.L d).Dom := (X.D.GG A.L d).co_mem v

/-- **引理 15.9 的恒等式。** -/
theorem compet_field (hC : X.Comp S) (hσ : ∀ c, (σ c).1 ∈ (X.D.GG A.L c.1).Dom ∧ (σ c).2 ∈ (X.D.GG A.L c.1).Dom) :
    X.B + ∑ c ∈ Ef S σ, X.D.Ic A.L c.1 (S.om' σ c).1 = ml X.a (X.Phi S σ) + ml X.b (X.PhiG S σ) + X.Er S σ := by
  have hS := hC.nxt
  -- 逐个胞腔
  have h1 : ∀ c ∈ Ef S σ, X.D.Ic A.L c.1 (S.om' σ c).1 = X.ac c.1 • X.D.Ic A.L c.1 (σ c).1 + X.bc c.1 • X.D.Ic A.L c.1 (σ c).2 +
      (X.Kc c.1).tst (X.gv (pre S σ c) σ c) := fun c hc => by
    have e1 : (S.om' σ c).1 = X.ac c.1 • (σ c).1 + X.bc c.1 • (σ c).2 + (lsv (X.gv (pre S σ c) σ c)).c := by
      rw [Strat.om', if_pos (show c ∈ S.finA σ (Fintype.card A.C) ∅ from hc), Strat.cmp, hC.a, hC.b, hC.g]; rfl
    rw [e1, ← X.Ic_lsv]
    have d1 := (hσ c).1; have d2 := (hσ c).2
    set G := X.D.GG A.L c.1 with hG
    show G.I _ = _ • G.I _ + _ • G.I _ + G.I _
    rw [G.I_add (G.Dom.add_mem (G.Dom.smul_mem _ d1) (G.Dom.smul_mem _ d2)) (X.lsv_mem _ _), G.I_add (G.Dom.smul_mem _ d1) (G.Dom.smul_mem _ d2),
      G.I_smul _ d1, G.I_smul _ d2]
  -- 补偿之和
  have h2 : ∑ d ∈ Ef S σ, (X.Kc d.1).tst (X.gv (pre S σ d) σ d) =
      -(∑ c ∈ Ef S σ, (X.Fc c.1 (σ c).1 - X.D.it A.L c.1.lev (mc c (σ c)) (X.Fc c.1 (σ c).1)) +
        ∑ Q ∈ T.Cs, (X.FQ Q - X.D.it A.L (A.J + 1) (mQ T Q) (X.FQ Q))) := by
    have e1 : ∀ d ∈ Ef S σ, (X.Kc d.1).tst (X.gv (pre S σ d) σ d) =
        -(∑ c ∈ Ef S σ, (X.Kc d.1).tst (X.g1 d c (σ c)) + ∑ Q ∈ T.Cs, (X.Kc d.1).tst (X.g2 d Q)) := fun d hd => by
      rw [gv, X.g1_pre hS hd, tst_neg, tst_add, tst_sum, tst_sum]
    rw [Finset.sum_congr rfl e1, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Ef S σ) (t := T.Cs)]
    congr 2
    · exact Finset.sum_congr rfl fun c hc => X.comp_c hS hc
    · exact Finset.sum_congr rfl fun Q hQ => X.comp_Q hS hQ
  -- `Σ F_Q = (1 - a) B`
  have h3 : ∑ Q ∈ T.Cs, X.FQ Q = X.B - ml X.a X.B := by
    ext x
    rw [sm_sum_apply]
    show ∑ Q ∈ T.Cs, (1 - (X.a : E3 → ℝ) x) * ((X.et Q : E3 → ℝ) x * (X.B : E3 → ℝ) x) = (X.B : E3 → ℝ) x - (X.a : E3 → ℝ) x * (X.B : E3 → ℝ) x
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hx : ‖x - X.z‖ ≤ X.r₂
    · rw [X.et_sum x hx]; ring
    · rw [X.a_out x (not_le.1 hx)]; ring
  have h4 : ∀ c : A.C, X.Fc c.1 (σ c).1 = X.ac c.1 • X.D.Ic A.L c.1 (σ c).1 - ml X.a (X.D.Ic A.L c.1 (σ c).1) := fun c => by
    ext x
    show (X.ac c.1 * 1 - (X.a : E3 → ℝ) x) * _ = X.ac c.1 * _ - _ * _
    ring
  have h5 : ∀ c : A.C, X.Gc c.1 (σ c).2 = X.bc c.1 • X.D.Ic A.L c.1 (σ c).2 - ml X.b (X.D.Ic A.L c.1 (σ c).2) := fun c => by
    ext x
    show (X.bc c.1 * 1 - (X.b : E3 → ℝ) x) * _ = X.bc c.1 * _ - _ * _
    ring
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_add_distrib, h2, Finset.sum_sub_distrib, h3, Er, Phi, PhiG, map_add, map_sum, h4, h5]
  abel

end

end Cpt

end FC

end Flow

end ConformalPhi4
