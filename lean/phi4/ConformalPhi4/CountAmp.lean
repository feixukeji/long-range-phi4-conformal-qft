/-
引理 15.4 的第二半：幅度坏块的个数，由 `φ⁴` 能量、`L^{-3} x` 与不正则胞腔控制；(15.8)。
-/
import ConformalPhi4.AmpBad

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD

/-- 子块。 -/
noncomputable def chd (L : ℕ) (a : Pos) : Finset Pos := Fintype.piFinset fun k => Finset.Icc ((L : ℤ) * a k - ((L : ℤ) - 1) / 2) ((L : ℤ) * a k + ((L : ℤ) - 1) / 2)

lemma chd_card {L : ℕ} (hL : Odd L) (a : Pos) : (chd L a).card = L ^ 3 := by
  obtain ⟨m, rfl⟩ := hL
  unfold chd
  rw [Fintype.card_piFinset]
  have : ∀ k : Fin 3, (Finset.Icc (((2 * m + 1 : ℕ) : ℤ) * a k - (((2 * m + 1 : ℕ) : ℤ) - 1) / 2) (((2 * m + 1 : ℕ) : ℤ) * a k + (((2 * m + 1 : ℕ) : ℤ) - 1) / 2)).card = 2 * m + 1 := fun k => by
    rw [Int.card_Icc]; push_cast
    have : (2 * (m : ℤ) + 1 - 1) / 2 = m := by omega
    rw [this]; ring_nf; omega
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma chd_par {L : ℕ} (hL : Odd L) {a b : Pos} (h : b ∈ chd L a) : par L b = a := by
  obtain ⟨m, rfl⟩ := hL
  funext k
  have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h k)
  simp only [par]
  push_cast at h1 ⊢
  have e1 : (2 * (m : ℤ) + 1 - 1) / 2 = m := by omega
  have e2 : (2 * (m : ℤ) + 1) / 2 = m := by omega
  rw [e1] at h1; rw [e2]
  have h2 : (0 : ℤ) < 2 * m + 1 := by positivity
  refine le_antisymm (Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul h2 ?_)) (Int.le_ediv_of_mul_le h2 ?_)
  · nlinarith [h1.1, h1.2]
  · nlinarith [h1.1, h1.2]

namespace Cpt

variable {A : Alg} {T : A.Sta} {X : Cpt A T}

open Classical in
section

variable {N : ℕ} {w ϱ Ce : ℝ} {bQ : Blk → ℝ} (O : X.Ok N w ϱ Ce bQ)
variable {S : Strat A.C} (hS : S.nxt = A.nxt) {σ : A.C → Yc}

/-- 终块。 -/
noncomputable def fin' (S : Strat A.C) (σ : A.C → Yc) : Finset Blk := tl A.L (Ωf S σ) A.J

lemma Ωf_top : Ωf S σ (A.J + 1) = ∅ := Om_top A.odd.pos

lemma mem_fin' {Q : Blk} : Q ∈ fin' S σ ↔ Q.lev ≤ A.J ∧ Fin' (Ωf S σ) A.L Q := by
  rw [fin', mem_tl, mem_fz, mem_act]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact ⟨h1.le, h2, h3⟩
    · refine ⟨h1.le, by rw [h1]; exact h2, ?_⟩
      rw [h1, Ωf_top]; exact Finset.notMem_empty _
  · rintro ⟨h1, h2, h3⟩
    rcases h1.lt_or_eq with h | h
    · exact Or.inl ⟨h, h2, h3⟩
    · exact Or.inr ⟨h, by rw [← h]; exact h2⟩

/-- 扩大的半径。 -/
def rq (A : Alg) (ρ : ℕ) : ℕ := ρ + 2 * A.L ^ (A.J + 1)

/-- 有好的终子块。 -/
def Good (S : Strat A.C) (σ : A.C → Yc) (Q Q' : Blk) : Prop := Q'.lev + 1 = Q.lev ∧ par A.L Q'.pos = Q.pos ∧ Q'.pos ∈ Ωf S σ Q'.lev ∧
  ∀ c ∈ Ef S σ, c.1.lev < Q.lev → ∀ x ∈ Cq A.L Q', x ∈ Sq A.L c.1 → Q.lev ≤ c.1.lev + 2 ∧ A.p c.1 (σ c) = 0

lemma AB_bad {Q : Blk} (h : A.AB (Ef S σ) σ Q) : Q.pos ∉ Ωf S σ Q.lev := fun h1 =>
  Fin'.ntbad h1 (A.Qs_lev _ h.1) (Or.inr (Or.inr ⟨Q, h, le_rfl, sub_refl Q⟩))

lemma ctr_child {Q Q' : Blk} (hl : Q'.lev + 1 = Q.lev) (hp : par A.L Q'.pos = Q.pos) (k : Fin 3) : |ctr A.L Q' k - ctr A.L Q k| ≤ (A.L : ℤ) ^ Q.lev := by
  have h2 := par_bound A.odd (Q'.pos k)
  have hq : (0 : ℤ) < (A.L : ℤ) ^ Q'.lev := by have := A.odd.pos; positivity
  have e : ctr A.L Q' k - ctr A.L Q k = (A.L : ℤ) ^ Q'.lev * (Q'.pos k - A.L * Q.pos k) := by simp only [ctr, ← hl]; rw [pow_succ]; ring
  have h3 : 2 * |Q'.pos k - A.L * Q.pos k| ≤ A.L - 1 := by rw [← hp]; exact h2
  rw [e, abs_mul, abs_of_pos hq, ← hl, pow_succ]
  nlinarith [abs_nonneg (Q'.pos k - A.L * Q.pos k)]

include hS O in
/-- 三种情形。 -/
lemma Ok.cases3 (hBx : ∀ a : Pos, (∀ k, 2 * |a k| ≤ T.ρ₀) → a ∈ A.Bx) {Q : Blk} (hQ : A.AB (Ef S σ) σ Q) :
    (∃ Q', Good S σ Q Q') ∨ (2 ≤ Q.lev ∧ ∀ b, par A.L b = Q.pos → b ∉ Ωf S σ (Q.lev - 1)) ∨
      (Q.lev = 1 ∧ ∃ c ∈ Ef S σ, c.1.lev = 0 ∧ 1 ≤ A.p c.1 (σ c) ∧ ∃ x ∈ Cq A.L ⟨0, fun k => A.L * Q.pos k⟩, x ∈ Sq A.L c.1) := by
  have hk := A.Qs_lev _ hQ.1
  have hb := AB_bad hQ
  rcases Nat.lt_or_ge Q.lev 2 with h2 | h2
  · -- 层 1
    have h1 : Q.lev = 1 := by omega
    set Q' : Blk := ⟨0, fun k => A.L * Q.pos k⟩ with hQ'
    have hp : par A.L Q'.pos = Q.pos := par_mul A.odd.pos Q.pos
    have hB : Q'.pos ∈ Ωf S σ 0 := by
      refine hBx _ fun k => ?_
      have h3 : ¬ A.sb Q.lev Q.pos := hQ.2.1
      by_contra h4
      push Not at h4
      refine h3 ((T.sb_iff _ _).2 (Or.inr (Or.inr ⟨hk, k, ?_⟩)))
      have e : ctr A.L ⟨Q.lev, Q.pos⟩ k = A.L * Q.pos k := by simp only [ctr, h1, pow_one]
      have h5 := side_pos A.odd.pos Q
      show T.ρ₀ < 2 * |ctr A.L ⟨Q.lev, Q.pos⟩ k| + side A.L Q
      rw [e]
      have h6 : T.ρ₀ < 2 * |(A.L : ℤ) * Q.pos k| := h4
      linarith
    by_cases hg : ∀ c ∈ Ef S σ, c.1.lev < Q.lev → ∀ x ∈ Cq A.L Q', x ∈ Sq A.L c.1 → A.p c.1 (σ c) = 0
    · exact Or.inl ⟨Q', by show 0 + 1 = _; omega, hp, hB, fun c hc hl x hx hs => ⟨by omega, hg c hc hl x hx hs⟩⟩
    · push Not at hg
      obtain ⟨c, hc, hl, x, hx, hs, hp0⟩ := hg
      exact Or.inr (Or.inr ⟨h1, c, hc, by omega, by omega, x, hx, hs⟩)
  · by_cases h : ∀ b, par A.L b = Q.pos → b ∉ Ωf S σ (Q.lev - 1)
    · exact Or.inr (Or.inl ⟨h2, h⟩)
    · push Not at h
      obtain ⟨b, hb1, hb2⟩ := h
      have hQf : Fin' (Ωf S σ) A.L ⟨Q.lev - 1, b⟩ := ⟨hb2, by
        show par A.L b ∉ Ωf S σ (Q.lev - 1 + 1)
        rw [hb1, show Q.lev - 1 + 1 = Q.lev by omega]; exact hb⟩
      refine Or.inl ⟨⟨Q.lev - 1, b⟩, by show Q.lev - 1 + 1 = _; omega, hb1, hb2, fun c hc hl x hx hs => ?_⟩
      obtain ⟨h3, h4, _⟩ := O.src_reg hS hQf (show 1 ≤ Q.lev - 1 by omega) hc hs hx
      have h3' : Q.lev - 1 ≤ c.1.lev + 1 := h3
      have h4' : A.p c.1 (σ c) ≤ c.1.lev - (Q.lev - 1) := h4
      exact ⟨by omega, by omega⟩

include hS O in
/-- **幅度坏块的个数。** -/
theorem Ok.count2 (hN : 1 ≤ N) (hBx : ∀ a : Pos, (∀ k, 2 * |a k| ≤ T.ρ₀) → a ∈ A.Bx) {Am : ℝ} (hAm : 2 * (CB A.L N * ϱ) ≤ Am)
    (hamp : ∀ Q, A.Amp Q σ → Am * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) ≤ |amp X Q σ|) (z : Pos) (ρ : ℕ) :
    ((ABs S σ z ρ).card : ℝ) ≤ 16 * (A.L : ℝ) ^ 6 / Am ^ 4 * ∑ Q ∈ (fin' S σ).filter (InR A.L z (rq A ρ)), en X.D.Δ A.L (X.Phi S σ) Q +
      ((A.L : ℝ) ^ 3)⁻¹ * xR S σ z (rq A ρ) + 8 * ((Ef S σ).filter fun c => 1 ≤ A.p c.1 (σ c) ∧ InR A.L z (rq A ρ) c.1).card := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hϱ := O.ϱ1
  have hCB : 0 < CB A.L N := by unfold CB; have := CΦ_pos (A := A) (N := N); positivity
  have hAm0 : 0 < Am := lt_of_lt_of_le (by positivity) hAm
  set S1 := (ABs S σ z ρ).filter fun Q => ∃ Q', Good S σ Q Q' with hS1
  set S2 := (ABs S σ z ρ).filter fun Q => 2 ≤ Q.lev ∧ ∀ b, par A.L b = Q.pos → b ∉ Ωf S σ (Q.lev - 1) with hS2
  set S3 := (ABs S σ z ρ).filter fun Q => Q.lev = 1 ∧ ∃ c ∈ Ef S σ, c.1.lev = 0 ∧ 1 ≤ A.p c.1 (σ c) ∧ ∃ x ∈ Cq A.L ⟨0, fun k => A.L * Q.pos k⟩, x ∈ Sq A.L c.1 with hS3
  have hAB : ∀ Q ∈ ABs S σ z ρ, A.AB (Ef S σ) σ Q ∧ InR A.L z ρ Q := fun Q hQ => (Finset.mem_filter.1 hQ).2
  have hlev : ∀ Q ∈ ABs S σ z ρ, 1 ≤ Q.lev ∧ Q.lev ≤ A.J := fun Q hQ => by
    have h := (hAB Q hQ).1.1
    exact ⟨A.Qs_lev _ h, A.Cl_lev _ (T.Qs_cell _ h)⟩
  have hup : ∀ i ≤ A.J, (A.L : ℤ) ^ i ≤ (A.L : ℤ) ^ (A.J + 1) := fun i hi => pow_le_pow_right₀ (by have := A.odd.pos; omega) (by omega)
  have hc : (ABs S σ z ρ).card ≤ S1.card + S2.card + S3.card := by
    have : ABs S σ z ρ ⊆ S1 ∪ S2 ∪ S3 := fun Q hQ => by
      rcases O.cases3 hS hBx (hAB Q hQ).1 with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hQ, h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hQ, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hQ, h⟩)
    exact (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  -- 第一类
  have c1 : (S1.card : ℝ) ≤ 16 * (A.L : ℝ) ^ 6 / Am ^ 4 * ∑ Q ∈ (fin' S σ).filter (InR A.L z (rq A ρ)), en X.D.Δ A.L (X.Phi S σ) Q := by
    have hex : ∀ Q ∈ S1, ∃ Q', Good S σ Q Q' := fun Q hQ => (Finset.mem_filter.1 hQ).2
    choose! g hg using hex
    have hinj : Set.InjOn g S1 := fun Q hQ P hP h => by
      have h1 := hg Q hQ; have h2 := hg P hP
      rw [h] at h1
      exact Blk.ext (h1.1.symm.trans h2.1) (h1.2.1.symm.trans h2.2.1)
    have h1 : ∀ Q ∈ S1, (1 : ℝ) ≤ 16 * (A.L : ℝ) ^ 6 / Am ^ 4 * en X.D.Δ A.L (X.Phi S σ) (g Q) := fun Q hQ => by
      obtain ⟨k1, k2, k3, k4⟩ := hg Q hQ
      have hQ' := (hAB Q (Finset.mem_filter.1 hQ).1).1
      set u : ℝ := (A.L : ℝ) ^ (g Q).lev with hu
      have hu0 : 0 < u := by positivity
      have e : (A.L : ℝ) ^ Q.lev = A.L * u := by rw [← k1, pow_succ]; ring
      have h2 : (Am / (2 * (A.L : ℝ) ^ X.D.Δ)) ^ 4 ≤ en X.D.Δ A.L (X.Phi S σ) (g Q) := by
        refine en_ge A.odd.pos (by positivity) fun x hx => ?_
        have h3 := O.amp_low hS hN hQ' k1 k2 k4 hx
        have h4 := hamp Q hQ'.2.2.2
        have h5 : 0 ≤ ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by positivity
        have h6 : Am / 2 * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) ≤ |(X.Phi S σ : E3 → ℝ) x| := by nlinarith
        refine le_trans (le_of_eq ?_) h6
        change Am / (2 * (A.L : ℝ) ^ X.D.Δ) * u ^ (-X.D.Δ) = _
        rw [e, Real.mul_rpow hL.le hu0.le, Real.rpow_neg hL.le]; field_simp
      have h3 : ((A.L : ℝ) ^ X.D.Δ) ^ 4 ≤ (A.L : ℝ) ^ 6 := by
        rw [← Real.rpow_natCast (_ ^ X.D.Δ) 4, ← Real.rpow_mul hL.le, ← Real.rpow_natCast (A.L : ℝ) 6]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by have := X.D.hΔ'; push_cast; linarith)
      calc (1 : ℝ) = 16 * ((A.L : ℝ) ^ X.D.Δ) ^ 4 / Am ^ 4 * (Am / (2 * (A.L : ℝ) ^ X.D.Δ)) ^ 4 := by field_simp; norm_num
        _ ≤ _ := by gcongr
    calc (S1.card : ℝ) = ∑ _Q ∈ S1, (1 : ℝ) := by simp
      _ ≤ ∑ Q ∈ S1, 16 * (A.L : ℝ) ^ 6 / Am ^ 4 * en X.D.Δ A.L (X.Phi S σ) (g Q) := Finset.sum_le_sum h1
      _ = 16 * (A.L : ℝ) ^ 6 / Am ^ 4 * ∑ Q ∈ S1.image g, en X.D.Δ A.L (X.Phi S σ) Q := by rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun Q' hQ' => ?_) fun _ _ _ => en_nonneg _ _
          obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
          obtain ⟨k1, k2, k3, _⟩ := hg Q hQ
          have h2 := (Finset.mem_filter.1 hQ).1
          have h3 := hlev Q h2
          refine Finset.mem_filter.2 ⟨mem_fin'.2 ⟨by omega, k3, ?_⟩, fun k => ?_⟩
          · rw [k2, k1]; exact AB_bad (hAB Q h2).1
          · have h4 := (hAB Q h2).2 k
            have h5 := ctr_child k1 k2 k
            have h6 := abs_sub_le (ctr A.L (g Q) k) (ctr A.L Q k) (z k)
            have h7 := hup Q.lev h3.2
            have : (0 : ℤ) < (A.L : ℤ) ^ (A.J + 1) := by have := A.odd.pos; positivity
            unfold rq; push_cast; linarith
  -- 第二类
  have c2 : (S2.card : ℝ) ≤ ((A.L : ℝ) ^ 3)⁻¹ * xR S σ z (rq A ρ) := by
    have h1 : S2.card * A.L ^ 3 ≤ xR S σ z (rq A ρ) := by
      have e1 : S2.card * A.L ^ 3 = (S2.sigma fun Q => chd A.L Q.pos).card := by
        rw [Finset.card_sigma, Finset.sum_congr rfl fun Q _ => chd_card A.odd Q.pos, Finset.sum_const, smul_eq_mul]
      have e2 : xR S σ z (rq A ρ) = ((Finset.Icc 1 A.J).sigma fun j => XB S σ z (rq A ρ) j).card := by rw [Finset.card_sigma]; rfl
      rw [e1, e2]
      refine Finset.card_le_card_of_injOn (fun q => ⟨q.1.lev - 1, q.2⟩) (fun q hq => ?_) fun q hq q' hq' h => ?_
      · obtain ⟨h2, h3⟩ := Finset.mem_sigma.1 hq
        obtain ⟨h4, h5, h6⟩ := Finset.mem_filter.1 h2
        have h7 := chd_par A.odd h3
        have h8 := hlev q.1 h4
        refine Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨by show 1 ≤ q.1.lev - 1; omega, by show q.1.lev - 1 ≤ A.J; omega⟩, Finset.mem_filter.2 ⟨(mem_bxP A.odd.pos).2 fun k => ?_, h6 _ h7⟩⟩
        have h9 := (hAB q.1 h4).2 k
        have h10 := ctr_child (A := A) (Q := q.1) (Q' := ⟨q.1.lev - 1, q.2⟩) (by show q.1.lev - 1 + 1 = _; omega) h7 k
        have h11 := abs_sub_le (ctr A.L ⟨q.1.lev - 1, q.2⟩ k) (ctr A.L q.1 k) (z k)
        have h12 := hup q.1.lev h8.2
        have : (0 : ℤ) < (A.L : ℤ) ^ (A.J + 1) := by have := A.odd.pos; positivity
        show |ctr A.L ⟨q.1.lev - 1, q.2⟩ k - z k| ≤ _
        unfold rq; push_cast; linarith
      · obtain ⟨h2, h3⟩ := Finset.mem_sigma.1 hq
        obtain ⟨h2', h3'⟩ := Finset.mem_sigma.1 hq'
        have h4 := (Finset.mem_filter.1 h2).2.1; have h4' := (Finset.mem_filter.1 h2').2.1
        obtain ⟨Q, b⟩ := q; obtain ⟨Q', b'⟩ := q'
        simp only [Sigma.mk.injEq] at h
        obtain ⟨h5, h6⟩ := h
        have h6 : b = b' := eq_of_heq h6
        subst h6
        have h7 : Q = Q' := Blk.ext (by simp only at h4 h4' h5; omega) ((chd_par A.odd h3).symm.trans (chd_par A.odd h3'))
        subst h7; rfl
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact_mod_cast h1
  -- 第三类
  have c3 : (S3.card : ℝ) ≤ 8 * ((Ef S σ).filter fun c => 1 ≤ A.p c.1 (σ c) ∧ InR A.L z (rq A ρ) c.1).card := by
    set G := (Ef S σ).filter fun c => 1 ≤ A.p c.1 (σ c) ∧ InR A.L z (rq A ρ) c.1 with hG
    set nr : A.C → Blk → Prop := fun c Q => Q.lev = 1 ∧ ∀ k, |(A.L : ℝ) * Q.pos k - ctr A.L c.1 k| ≤ A.L / 2 with hnr
    have hd : ∀ Q ∈ S3, ∃ c ∈ G, nr c Q := fun Q hQ => by
      obtain ⟨h1, h2, c, hc, hl, hp, x, hx, hs⟩ := Finset.mem_filter.1 hQ
      have hk : ∀ k, |(A.L : ℝ) * Q.pos k - ctr A.L c.1 k| ≤ A.L / 2 := fun k => by
        have h3 := hx k
        have h4 := (hs k).trans (O.Sq_r c.1)
        have e : ((ctr A.L (⟨0, fun k => A.L * Q.pos k⟩ : Blk) k : ℤ) : ℝ) = A.L * Q.pos k := by simp [ctr]
        rw [e, abs_sub_comm] at h3
        rw [hl, pow_zero, mul_one] at h4
        have h5 := abs_sub_le ((A.L : ℝ) * Q.pos k) (x k) (ctr A.L c.1 k)
        have h6 : (2 * A.r + 4 : ℝ) ≤ A.L := by exact_mod_cast A.r_le
        have h7 : (A.L : ℝ) ^ (⟨0, fun k => A.L * Q.pos k⟩ : Blk).lev / 2 = 1 / 2 := by simp
        rw [h7] at h3
        linarith
      refine ⟨c, Finset.mem_filter.2 ⟨hc, hp, fun k => ?_⟩, h2, hk⟩
      have h3 := (hAB Q h1).2 k
      have e : ctr A.L Q k = A.L * Q.pos k := by simp only [ctr, h2, pow_one]
      rw [e] at h3
      have h4 : |(A.L : ℤ) * Q.pos k - ctr A.L c.1 k| ≤ A.L := by
        have : |(A.L : ℝ) * Q.pos k - ctr A.L c.1 k| ≤ A.L := (hk k).trans (by linarith)
        exact_mod_cast this
      have h5 := abs_sub_le (ctr A.L c.1 k) (A.L * Q.pos k) (z k)
      rw [abs_sub_comm (ctr A.L c.1 k) (A.L * Q.pos k)] at h5
      have h6 : (A.L : ℤ) ≤ (A.L : ℤ) ^ (A.J + 1) := by
        have := hup 1 (h2 ▸ (hlev Q h1).2); rwa [pow_one] at this
      have : (0 : ℤ) < (A.L : ℤ) ^ (A.J + 1) := by have := A.odd.pos; positivity
      unfold rq; push_cast; linarith
    have h1 : S3 ⊆ G.biUnion fun c => S3.filter (nr c) := fun Q hQ => by
      obtain ⟨c, hc, h⟩ := hd Q hQ
      exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨hQ, h⟩⟩
    have h2 : ∀ c ∈ G, ((S3.filter (nr c)).card : ℝ) ≤ 8 := fun c _ => by
      have h3 : (S3.filter (nr c)).card = ((S3.filter (nr c)).image Blk.pos).card :=
        (Finset.card_image_of_injOn fun P hP Q hQ h => Blk.ext ((Finset.mem_filter.1 hP).2.1.trans (Finset.mem_filter.1 hQ).2.1.symm) h).symm
      rw [h3]
      have h4 := card_pos (y := ct A.L c.1) hL (by positivity : (0 : ℝ) ≤ A.L / 2) ((S3.filter (nr c)).image Blk.pos) fun a ha k => by
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 ha
        exact (Finset.mem_filter.1 hQ).2.2 k
      refine h4.trans (le_of_eq ?_)
      field_simp; norm_num
    calc (S3.card : ℝ) ≤ ((G.biUnion fun c => S3.filter (nr c)).card : ℝ) := by exact_mod_cast Finset.card_le_card h1
      _ ≤ ∑ c ∈ G, ((S3.filter (nr c)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ G, (8 : ℝ) := Finset.sum_le_sum h2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ((ABs S σ z ρ).card : ℝ) ≤ S1.card + S2.card + S3.card := by exact_mod_cast hc
    _ ≤ _ := add_le_add (add_le_add c1 c2) c3

end

end Cpt

end FC

end Flow

end ConformalPhi4
