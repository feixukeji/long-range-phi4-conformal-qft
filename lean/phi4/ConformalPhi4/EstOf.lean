/-
一步中全部单项估计 `Step.Est`，由 `Bulk.Est`（附录 B）推出。体的一步与可变尺度的一步都用它。
-/
import ConformalPhi4.BulkFlow

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ}

namespace Bulk

variable {F : Fld 𝔽 L} {B : Bulk F}
  {Λ Fz Um : Finset Blk} {q : Blk → Blk} {κ₀ cP R : ℝ} {Vo : Blk → 𝔽 → ℝ}
  {i D : ℕ} {S : Finset (B.N i).C} {K : Finset Blk → 𝔽 → ℝ} {k : Finset Blk → ℝ}

lemma nice_up {x : Blk} {a : 𝔽 → ℝ} (h : F.Nice {x} a) : F.Nice {up (L := L) x} a :=
  ⟨fun φ ψ h1 => h.loc φ ψ fun y hy => by
    rw [mem_singleton] at hy; subst hy
    exact le_antisymm ((F.p_up y _).trans (h1 _ (mem_singleton_self _)).le) (apply_nonneg _ _),
    h.meas, h.sm⟩

lemma XD.up_of (h : XD (L := L) Λ Um q) {l x : Blk} (hl : l ∈ Um.image q) (hx : x ∈ kids L {l}) :
    x ∈ Um ∧ up (L := L) x = l := by
  rw [← h.fibre l hl] at hx
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  have h3 : x ∈ Um := by
    by_contra h4
    exact h.sep x h1 h4 (by rw [h.q_off x h1 h4] at h2; rw [h2]; exact hl)
  exact ⟨h3, by rw [← h.hq x h3]; exact h2⟩

lemma XD.nice_vL (h : XD (L := L) Λ Um q) {l : Blk} (hl : l ∈ Um.image q) :
    F.Nice {l} fun φ => vL q Λ (vS Um B.Vt Vo φ) l := by
  simp only [h.vL_eq (B := B) hl]
  refine (Nice.sum _ fun x hx => ?_).neg.exp
  have h1 := nice_up (B.nice_Vt x)
  rwa [(h.up_of hl hx).2] at h1

/-- 含 `l` 的、实际用到的小集。 -/
lemma XD.filter_eq (h : XD (L := L) Λ Um q) (l : Blk) :
    (sm L l).filter (fun W => W ∈ SmA L (Um.image q)) =
      (SmA L (Um.image q)).filter fun W => l ∈ W := by
  ext W
  simp only [mem_filter]
  exact ⟨fun h1 => ⟨h1.2, (mem_filter.1 h1.1).2⟩, fun h1 => ⟨h.sm_of h1.1 h1.2, h1.1⟩⟩

lemma XD.newW_eq (h : XD (L := L) Λ Um q) {l : Blk} (hl : l ∈ Um.image q) (φ : 𝔽) :
    ((newW (vL q Λ (vS Um B.Vt Vo φ)) (B.fp φ) (SmA L (Um.image q)) l : ℝ) : ℂ) =
      Complex.exp (((-∑ x ∈ kids L {l}, B.Vt x φ : ℝ) : ℂ) + ∑ W ∈ sm L l,
        (if W ∈ SmA L (Um.image q) then 1 else 0) * ((B.Fn W l φ : ℝ) : ℂ)) := by
  have h1 : newW (vL q Λ (vS Um B.Vt Vo φ)) (B.fp φ) (SmA L (Um.image q)) l =
      Real.exp (-∑ x ∈ kids L {l}, B.Vt x φ +
        ∑ W ∈ (SmA L (Um.image q)).filter (fun W => l ∈ W), B.Fn W l φ) := by
    rw [newW, h.vL_eq hl, Real.exp_add, Real.exp_sum]; rfl
  rw [h1, ← h.filter_eq l, sum_filter]
  push_cast
  congr 2
  refine sum_congr rfl fun W _ => ?_
  split_ifs <;> simp

/-- 对一个小集的求和。 -/
lemma XD.sel (h : XD (L := L) Λ Um q) {W : Finset Blk} (hW : W ∈ SmA L (Um.image q)) (A : Finset Blk)
    (σ : ℂ) (g : Finset Blk → Blk → ℂ) :
    ∑ l ∈ A, ∑ W' ∈ sm L l, (if W' = W then σ else 0) * g W' l = σ * ∑ l ∈ W ∩ A, g W l := by
  have h1 : ∀ l ∈ A, ∑ W' ∈ sm L l, (if W' = W then σ else 0) * g W' l =
      if l ∈ W then σ * g W l else 0 := by
    intro l _
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq']
    refine if_congr ⟨fun h2 => (mem_filter.1 h2).2, fun h2 => h.sm_of hW h2⟩ rfl rfl
  rw [sum_congr rfl h1, ← sum_filter, mul_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext l; simp only [mem_filter, mem_inter]; tauto

lemma par_one {α : Type*} [DecidableEq α] (𝒜 : Finset α) {R' : ℝ} (hR' : 0 ≤ R')
    (b : ((_ : Blk) × Finset Blk) → ℂ) (hb : ∀ k, ‖b k‖ ≤ 1)
    (e : α → ((_ : Blk) × Finset Blk) → ℂ) (he : ∀ a k, ‖e a k‖ ≤ 1)
    (hu : ∀ k, ∀ a ∈ 𝒜, ∀ a' ∈ 𝒜, e a k ≠ 0 → e a' k ≠ 0 → a = a') (z : α → ℂ)
    (hz : ∀ a, ‖z a‖ ≤ R') (k : (_ : Blk) × Finset Blk) : ‖Jet.par 𝒜 b e z k‖ ≤ 1 + R' := by
  refine (norm_add_le _ _).trans (add_le_add (hb k) ?_)
  by_cases h : ∃ a ∈ 𝒜, e a k ≠ 0
  · obtain ⟨a, ha, hne⟩ := h
    rw [sum_eq_single_of_mem a ha fun a' ha' hne' => ?_]
    · rw [norm_mul]
      calc ‖z a‖ * ‖e a k‖ ≤ R' * 1 := mul_le_mul (hz a) (he a k) (norm_nonneg _) hR'
        _ = R' := mul_one _
    · by_contra h1
      exact hne' (hu k a' ha' a ha (fun h2 => h1 (by rw [h2, mul_zero])) hne)
  · push Not at h
    rw [sum_eq_zero fun a ha => by rw [h a ha, mul_zero], norm_zero]; exact hR'

/-- 抽取因子的大小。 -/
noncomputable def ρR (R : ℝ) : ℝ := 7 * 4 ^ 8 * (2 / (R - 1))

lemma pow_bound {R : ℝ} (hR : 2 < R) {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 8 * n) :
    7 * 4 ^ m * (2 / (R - 1)) ^ n ≤ ρR R ^ n := by
  have h0 : 0 ≤ 2 / (R - 1) := by have : 0 < R - 1 := by linarith
                                  positivity
  rw [ρR, mul_pow, mul_pow, ← pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 n)
  exact mul_le_mul (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7) hn)
    (pow_le_pow_right₀ (by norm_num) hm) (by positivity) (by positivity)

lemma card_U_le {A : Finset Blk} {𝒲 : Finset (Finset Blk)} (h : 𝒲 ⊆ SmA L A) :
    (U 𝒲).card ≤ 8 * 𝒲.card := by
  rw [mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun W hW => (mem_SmA.1 (h hW)).2.2

lemma XD.lev1 (h : XD (L := L) Λ Um q) {l : Blk} (hl : l ∈ Um.image q) : 1 ≤ l.lev := by
  obtain ⟨j, hj⟩ := h.lev; rw [hj l hl]; omega

lemma sm_U {A : Finset Blk} {𝒲 : Finset (Finset Blk)} (h : 𝒲 ⊆ SmA L A) : U 𝒲 ⊆ A := by
  intro l hl
  obtain ⟨W, hW, hlW⟩ := mem_U.1 hl
  exact (mem_SmA.1 (h hW)).1 hlW

lemma cast_fp (φ : 𝔽) (W A : Finset Blk) :
    ((wt (B.fp φ W) A : ℝ) : ℂ) = Complex.exp (∑ l ∈ A, ((B.Fn W l φ : ℝ) : ℂ)) := by
  rw [wt, Complex.exp_sum]; push_cast; exact prod_congr rfl fun l _ => by rw [fp, Complex.ofReal_exp]

lemma cast_fm (φ : 𝔽) (W A : Finset Blk) :
    ((wt (B.fm φ W) A : ℝ) : ℂ) = Complex.exp (-1 * ∑ l ∈ A, ((B.Fn W l φ : ℝ) : ℂ)) := by
  rw [wt, neg_one_mul, ← sum_neg_distrib, Complex.exp_sum]; push_cast
  exact prod_congr rfl fun l _ => by rw [fm, Complex.ofReal_exp, Complex.ofReal_neg]

theorem extrPos (hE : B.Est κ₀ cP R) (h : XD (L := L) Λ Um q) (hR : 2 < R)
    {𝒲 : Finset (Finset Blk)} (h𝒲 : 𝒲 ⊆ SmA L (Um.image q)) (hne : 𝒲.Nonempty) :
    F.Bd (U 𝒲) (fun φ => wt (vL q Λ (vS Um B.Vt Vo φ)) (U 𝒲) *
      ∏ W ∈ 𝒲, (wt (B.fp φ W) W - 1)) (ρR R ^ 𝒲.card) := by
  have hU := sm_U h𝒲
  refine ⟨Nice.mul (Nice.prod _ fun l hl => (h.nice_vL (hU hl)).mono (singleton_subset_iff.2 hl))
    (Nice.prod _ fun W hW => Nice.sub (Nice.prod _ fun l hl => ?_) (nice_const _ _)),
    fun φ f hf => ?_⟩
  · exact (nice_Fn W l).exp.mono (singleton_subset_iff.2 (mem_U.2 ⟨W, hW, hl⟩))
  have h1 := alt_bound hE (R' := R - 1) (by linarith) (A := U 𝒲) (fun l hl => h.lev1 (hU hl)) 𝒲
    (fun _ => 0) (fun W k => if k.2 = W then 1 else 0) (fun z hz k _ => ?_) φ f hf
  · refine le_trans (le_of_eq (congrArg (fun g => J g 0) (funext fun s => ?_))) (h1.trans ?_)
    · push_cast
      congr 1
      · rw [wt, Complex.exp_sum]
        push_cast
        refine prod_congr rfl fun l hl => ?_
        rw [h.vL_eq (hU hl)]
        simp
      · refine prod_congr rfl fun W hW => ?_
        rw [cast_fp, h.sel (h𝒲 hW) (U 𝒲) 1 fun W l => ((B.Fn W l (φ + s • f) : ℝ) : ℂ), one_mul,
          inter_eq_left.2 fun l hl => mem_U.2 ⟨W, hW, hl⟩]
    · have h2 := mul_le_mul_of_nonneg_right (pow_bound hR (card_pos.2 hne) (card_U_le h𝒲))
        (F.prod_G_nonneg (U 𝒲) φ)
      refine le_trans (le_of_eq ?_) h2
      ring
  · have := par_one 𝒲 (R' := R - 1) (by linarith) (fun _ => 0) (fun _ => by simp)
      (fun W k => if k.2 = W then 1 else 0) (fun W k => by split_ifs <;> simp)
      (fun k a _ a' _ h1 h2 => by
        simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
        rw [← h1, ← h2]) z hz k
    linarith

theorem extrNeg (hE : B.Est κ₀ cP R) (h : XD (L := L) Λ Um q) (hR : 2 < R)
    {𝒲 : Finset (Finset Blk)} (h𝒲 : 𝒲 ⊆ SmA L (Um.image q)) (hne : 𝒲.Nonempty) {A : Finset Blk}
    (hA : A ⊆ U 𝒲) :
    F.Bd A (fun φ => wt (newW (vL q Λ (vS Um B.Vt Vo φ)) (B.fp φ) (SmA L (Um.image q))) A *
      ∏ W ∈ 𝒲, (wt (B.fm φ W) (W ∩ A) - 1)) (ρR R ^ 𝒲.card) := by
  have hU := hA.trans (sm_U h𝒲)
  refine ⟨Nice.mul (Nice.prod _ fun l hl => ((h.nice_vL (hU hl)).mul (Nice.prod _ fun W _ =>
      (nice_Fn W l).exp)).mono (singleton_subset_iff.2 hl))
    (Nice.prod _ fun W hW => Nice.sub (Nice.prod _ fun l hl => ?_) (nice_const _ _)),
    fun φ f hf => ?_⟩
  · exact (nice_Fn W l).neg.exp.mono (singleton_subset_iff.2 (mem_inter.1 hl).2)
  have h1 := alt_bound hE (R' := R - 1) (by linarith) (A := A) (fun l hl => h.lev1 (hU hl)) 𝒲
    (fun k => if k.2 ∈ SmA L (Um.image q) then 1 else 0) (fun W k => if k.2 = W then -1 else 0)
    (fun z hz k _ => ?_) φ f hf
  · refine le_trans (le_of_eq (congrArg (fun g => J g 0) (funext fun s => ?_))) (h1.trans ?_)
    · push_cast
      congr 1
      · rw [wt, Complex.exp_sum]
        push_cast
        refine prod_congr rfl fun l hl => ?_
        rw [h.newW_eq (hU hl)]
        push_cast; rfl
      · refine prod_congr rfl fun W hW => ?_
        rw [cast_fm, h.sel (h𝒲 hW) A (-1) fun W l => ((B.Fn W l (φ + s • f) : ℝ) : ℂ)]
    · have h2 := mul_le_mul_of_nonneg_right (pow_bound hR (card_pos.2 hne)
        ((card_le_card hA).trans (card_U_le h𝒲))) (F.prod_G_nonneg A φ)
      refine le_trans (le_of_eq ?_) h2
      ring
  · have := par_one 𝒲 (R' := R - 1) (by linarith)
      (fun k => if k.2 ∈ SmA L (Um.image q) then 1 else 0) (fun _ => by split_ifs <;> simp)
      (fun W k => if k.2 = W then -1 else 0) (fun W k => by split_ifs <;> simp)
      (fun k a _ a' _ h1 h2 => by
        simp only [ne_eq, ite_eq_right_iff, neg_eq_zero, one_ne_zero, imp_false, not_not] at h1 h2
        rw [← h1, ← h2]) z hz k
    linarith

/-- 真空能与耦合的递推。 -/
lemma cst_vn {l : Blk} (hl : 1 ≤ l.lev) {Nw : Finset Blk} (hN : l ∈ Nw) (φ : 𝔽) :
    B.cst Nw l * B.vn Nw Vo φ l =
      Real.exp (-∑ x ∈ kids L {l}, B.Vt x φ + ∑ W ∈ sm L l, B.Fn W l φ) := by
  rw [cst, vn, if_pos hN, if_pos hN, ← Real.exp_add, B.flow l hl, E0]
  congr 1
  simp only [Fn, sum_add_distrib]; ring

theorem bdry (hE : B.Est κ₀ cP R) (h : XD (L := L) Λ Um q) (hR : 2 < R) {l : Blk}
    (hl : l ∈ Um.image q) :
    F.Bd {l} (fun φ => P₃ q Λ (SmA L (Um.image q)) (vS Um B.Vt Vo φ) (B.fp φ)
      (B.vn (Um.image q) Vo φ) (B.cst (Um.image q)) l) (ρR R) := by
  have hl1 := h.lev1 hl
  have hP : ∀ φ, ((P₃ q Λ (SmA L (Um.image q)) (vS Um B.Vt Vo φ) (B.fp φ)
      (B.vn (Um.image q) Vo φ) (B.cst (Um.image q)) l : ℝ) : ℂ) =
      -(Complex.exp (∑ l ∈ ({l} : Finset Blk), (((-∑ x ∈ kids L {l}, B.Vt x φ : ℝ) : ℂ) +
        ∑ W ∈ sm L l, (if W ∈ SmA L (Um.image q) then 1 else 0) * ((B.Fn W l φ : ℝ) : ℂ))) *
        ∏ _a ∈ ({()} : Finset Unit), (Complex.exp (∑ l ∈ ({l} : Finset Blk), ∑ W ∈ sm L l,
          (if W ∈ SmA L (Um.image q) then 0 else 1) * ((B.Fn W l φ : ℝ) : ℂ)) - 1)) := by
    intro φ
    rw [P₃, cst_vn hl1 hl, Complex.ofReal_sub, h.newW_eq hl]
    simp only [sum_singleton, prod_singleton]
    rw [mul_sub, ← Complex.exp_add, mul_one, add_assoc, ← sum_add_distrib]
    have h1 : ∀ W ∈ sm L l, (if W ∈ SmA L (Um.image q) then (1 : ℂ) else 0) * ((B.Fn W l φ : ℝ) : ℂ) +
        (if W ∈ SmA L (Um.image q) then 0 else 1) * ((B.Fn W l φ : ℝ) : ℂ) =
        ((B.Fn W l φ : ℝ) : ℂ) := fun W _ => by split_ifs <;> simp
    rw [sum_congr rfl h1]
    push_cast; ring
  refine ⟨?_, fun φ f hf => ?_⟩
  · refine Nice.sub ((h.nice_vL hl).mul (Nice.prod _ fun W _ => (nice_Fn W l).exp)) ?_
    refine (nice_const _ _).mul ?_
    simp only [vn, if_pos hl]
    exact (B.nice_V l).neg.exp
  have h1 := alt_bound hE (R' := R - 1) (by linarith) (A := {l})
    (fun l' hl' => by rw [mem_singleton.1 hl']; exact hl1) ({()} : Finset Unit)
    (fun k => if k.2 ∈ SmA L (Um.image q) then 1 else 0)
    (fun _ k => if k.2 ∈ SmA L (Um.image q) then 0 else 1) (fun z hz k _ => ?_) φ f hf
  · simp only [hP]
    rw [J_neg]
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right (pow_bound (m := 1) hR le_rfl (by norm_num))
      (F.prod_G_nonneg {l} φ)
    rw [pow_one, pow_one, pow_one] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [card_singleton, card_singleton, pow_one, pow_one]; ring
  · have := par_one ({()} : Finset Unit) (R' := R - 1) (by linarith)
      (fun k => if k.2 ∈ SmA L (Um.image q) then 1 else 0) (fun _ => by split_ifs <;> simp)
      (fun _ k => if k.2 ∈ SmA L (Um.image q) then 0 else 1) (fun W k => by split_ifs <;> simp)
      (fun _ _ _ _ _ _ _ => rfl) z hz k
    linarith

end Bulk

end

end Flow

end ConformalPhi4
