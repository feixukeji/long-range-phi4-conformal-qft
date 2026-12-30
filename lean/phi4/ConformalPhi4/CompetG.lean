/-
引理 15.9(a)：补偿的能量，`Σ_d |g_d|² ≤ C (Σ_c ω_c² + Σ_P b_P²)`，`c` 取遍过渡区中不正则的已揭示胞腔。
-/
import ConformalPhi4.CompetZero

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD

/-- Schur 判别法。 -/
lemma schur {ι κ : Type*} (D : Finset ι) (C : Finset κ) (x β γ : ι → κ → ℝ) (a : κ → ℝ) {M₁ M₂ : ℝ} (hM : 0 ≤ M₁)
    (hβ : ∀ d ∈ D, ∀ c ∈ C, 0 ≤ β d c) (hγ : ∀ d ∈ D, ∀ c ∈ C, 0 ≤ γ d c) (hx : ∀ d ∈ D, ∀ c ∈ C, x d c ^ 2 ≤ β d c * (γ d c * a c ^ 2))
    (h1 : ∀ d ∈ D, ∑ c ∈ C, β d c ≤ M₁) (h2 : ∀ c ∈ C, ∑ d ∈ D, γ d c ≤ M₂) :
    ∑ d ∈ D, (∑ c ∈ C, x d c) ^ 2 ≤ M₁ * M₂ * ∑ c ∈ C, a c ^ 2 := by
  have h3 : ∀ d ∈ D, (∑ c ∈ C, x d c) ^ 2 ≤ M₁ * ∑ c ∈ C, γ d c * a c ^ 2 := fun d hd => by
    have h4 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul C (hβ d hd) (fun c hc => mul_nonneg (hγ d hd c hc) (sq_nonneg (a c))) (hx d hd)
    exact h4.trans (mul_le_mul_of_nonneg_right (h1 d hd) (Finset.sum_nonneg fun c hc => mul_nonneg (hγ d hd c hc) (sq_nonneg _)))
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h2 c hc) (sq_nonneg _)

lemma geo_rev {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) (i : ℕ) : ∑ j ∈ Finset.range i, r ^ (i - 1 - j) ≤ 2 := by
  rw [Finset.sum_range_reflect (fun q => r ^ q)]
  have h2 := sum_le_hasSum (f := fun q : ℕ => r ^ q) (Finset.range i) (fun q _ => (by positivity : (0 : ℝ) ≤ r ^ q)) (hasSum_geometric_of_lt_one h0 (by linarith))
  refine h2.trans ?_
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

namespace Cpt

variable {A : Alg} {T : A.Sta} {X : Cpt A T}

open Classical in
section

variable {N : ℕ} {w ϱ Ce : ℝ} {bQ : Blk → ℝ} (O : X.Ok N w ϱ Ce bQ)
variable {S : Strat A.C} {σ : A.C → Yc}

/-- 逐层求和，一般形式。 -/
lemma sum_by_lev (E : Finset A.C) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ → ℝ) (I : Finset ℕ) (hI : ∀ c ∈ E, c.1.lev ∈ I)
    (hn : ∀ i ∈ I, (((E.filter fun c => c.1.lev = i).card : ℕ) : ℝ) ≤ n i) : ∑ c ∈ E, f c.1.lev ≤ ∑ i ∈ I, n i * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to hI]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2], Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hn i hi) (hf i)

/-- 某层中，中心离 `z` 不远的胞腔的个数。 -/
lemma cnt_near (E : Finset A.C) (i : ℕ) (z : E3) {d n : ℝ} (hd : 0 ≤ d) (h : ∀ c ∈ E, c.1.lev = i ∧ ∀ k, |(ctr A.L c.1 k : ℝ) - z k| ≤ d)
    (hn : 2 * d + (A.L : ℝ) ^ i ≤ n * (A.L : ℝ) ^ i) : ((E.card : ℕ) : ℝ) ≤ n ^ 3 := by
  have hL := Lpos (A := A)
  have hq : (0 : ℝ) < (A.L : ℝ) ^ i := by positivity
  have h1 : E.card = (E.image fun c => c.1.pos).card :=
    (Finset.card_image_of_injOn fun c hc d hd h' => Subtype.ext (Blk.ext ((h c hc).1.trans (h d hd).1.symm) h')).symm
  rw [h1]
  have h2 := card_pos (y := z) hq hd (E.image fun c => c.1.pos) fun a ha k => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨h3, h4⟩ := h c hc
    simpa [ctr, h3] using h4 k
  refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
  have e : 2 * d / (A.L : ℝ) ^ i + 1 = (2 * d + (A.L : ℝ) ^ i) / (A.L : ℝ) ^ i := by field_simp
  rw [e, div_le_iff₀ hq]; exact hn

lemma it_src {c : A.C} {ξ : Xc} {q : ℕ} (hq : q < c.1.lev) {y : E3} (h : (X.D.it A.L c.1.lev q (X.Fc c.1 ξ) : E3 → ℝ) y ≠ 0) : y ∈ Sq A.L c.1 := by
  obtain ⟨z, h1, h2⟩ := X.it_near hq h
  intro k
  have h3 := Bc_iff.1 (X.Fc_near h1).1 k
  have h4 := (norm_le_pi_norm (z - y) k).trans h2
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h4
  exact (abs_sub_le _ (z k) _).trans (by linarith)

lemma it_srcQ {P : Blk} {q : ℕ} (hq : q < A.J + 1) {y : E3} (h : (X.D.it A.L (A.J + 1) q (X.FQ P) : E3 → ℝ) y ≠ 0) : y ∈ Nb A P := by
  obtain ⟨z, h1, h2⟩ := X.it_near hq h
  intro k
  have h3 := (X.FQ_near h1).1 k
  have h4 := (norm_le_pi_norm (z - y) k).trans h2
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h4
  exact (abs_sub_le _ (z k) _).trans (by linarith)

/-- `κ = K L^{-2}`。 -/
noncomputable def kap (X : Cpt A T) : ℝ := X.D.Kρ * (A.L : ℝ)⁻¹ ^ 2

lemma kap_nonneg : 0 ≤ X.kap := by unfold kap; have := X.D.Kρ_ge; positivity

include O in
lemma Ok.kap_num : 2 * X.kap ^ 2 * (A.L : ℝ) ^ 3 ≤ 1 / 2 := by
  have hL := Lpos (A := A)
  have hK := X.D.Kρ_ge
  have h1 := O.LK
  have h2 : 4 * X.D.Kρ ^ 2 ≤ A.L := by
    refine le_trans ?_ h1
    have : (1 : ℝ) ≤ (2 * X.D.Kρ) ^ 3 := one_le_pow₀ (by linarith)
    calc 4 * X.D.Kρ ^ 2 = (2 * X.D.Kρ) ^ 2 * 1 := by ring
      _ ≤ (2 * X.D.Kρ) ^ 2 * (2 * X.D.Kρ) ^ 3 := by gcongr
      _ = _ := by ring
  unfold kap
  have e : 2 * (X.D.Kρ * (A.L : ℝ)⁻¹ ^ 2) ^ 2 * (A.L : ℝ) ^ 3 = 2 * X.D.Kρ ^ 2 / A.L := by field_simp
  rw [e, div_le_iff₀ hL]; linarith

/-- 常数。 -/
noncomputable def Hg (X : Cpt A T) : ℝ := 216 * n1 X.D.ρ / X.D.ig
noncomputable def HQ (X : Cpt A T) (Ce : ℝ) : ℝ := 576 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 / X.D.ig

include O in
lemma Ok.g1_le (d c : A.C) (y : Yc) : ‖X.g1 d c y‖ ≤ if X.Rg c.1 ∧ 1 ≤ A.p c.1 y ∧ d.1.lev < c.1.lev ∧ (Qh A.L d.1 ∩ Sq A.L c.1).Nonempty then
    X.Hg * X.kap ^ (c.1.lev - 1 - d.1.lev) * X.D.om A.L (N + 2) c.1 y.1 else 0 := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hn := X.D.n1ρ_ge
  have hK := X.D.Kρ_ge
  have hig : 0 < X.D.ig := X.D.g1
  have h0 := X.D.om_nonneg (L := A.L) (N + 2) c.1 y.1
  unfold g1
  split_ifs with h1 h2 h2
  · -- 主要情形
    set q := c.1.lev - (d.1.lev + 1) with hq
    have e : c.1.lev - 1 - d.1.lev = q := by omega
    have hud : (0 : ℝ) < (A.L : ℝ) ^ d.1.lev := by positivity
    have huc : (0 : ℝ) < uu A.L c.1 := by positivity
    have h3 : Bdd univ (N + 2) (3 * ((A.L : ℝ) ^ (c.1.lev + 1) / w) * (uu A.L c.1 ^ (-X.D.Δ) * X.D.om A.L (N + 2) c.1 y.1)) (2 * (uu A.L c.1)⁻¹ * 1) (X.Fc c.1 y.1) := by
      rw [mul_one]; exact O.src O.a_bd c.2 y.1
    have hw := O.w0
    have h4 := O.res (m := q) (by omega) rfl (le_refl (1 : ℝ)) (by positivity) h3
    have h5 := O.w_ratio c
    have h6 := X.D.vec_norm A.odd.pos d.1 (X.D.it A.L c.1.lev q (X.Fc c.1 y.1)) (B := 108 * n1 X.D.ρ * X.kap ^ q * (uu A.L c.1 ^ (-X.D.Δ) * X.D.om A.L (N + 2) c.1 y.1))
      (by have := kap_nonneg (X := X); positivity) fun z _ => by
        have := h4 [] (by simp) z (mem_univ _)
        rw [List.length_nil, pow_zero, mul_one] at this
        refine (show |(X.D.it A.L c.1.lev q (X.Fc c.1 y.1) : E3 → ℝ) z| ≤ _ from this).trans ?_
        have e2 : X.D.Kρ ^ q * ((A.L : ℝ) ^ q)⁻¹ ^ 2 = X.kap ^ q := by unfold kap; rw [mul_pow, inv_pow]; ring
        rw [e2]
        have := kap_nonneg (X := X)
        calc _ ≤ 36 * n1 X.D.ρ * 1 ^ 2 * X.kap ^ q * (3 * 1 * (uu A.L c.1 ^ (-X.D.Δ) * X.D.om A.L (N + 2) c.1 y.1)) := by gcongr
          _ = _ := by ring
    refine h6.trans ?_
    rw [e]
    have h7 : ((A.L : ℝ) ^ d.1.lev) ^ X.D.Δ * uu A.L c.1 ^ (-X.D.Δ) ≤ 1 := by
      rw [Real.rpow_neg huc.le, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact Real.rpow_le_rpow hud.le (pow_up (by omega)) (by have := X.D.hΔ; linarith)
    have hk := kap_nonneg (X := X)
    calc _ = X.Hg * X.kap ^ q * X.D.om A.L (N + 2) c.1 y.1 * (((A.L : ℝ) ^ d.1.lev) ^ X.D.Δ * uu A.L c.1 ^ (-X.D.Δ)) := by unfold Hg; field_simp; ring
      _ ≤ X.Hg * X.kap ^ q * X.D.om A.L (N + 2) c.1 y.1 * 1 := mul_le_mul_of_nonneg_left h7 (by unfold Hg; positivity)
      _ = _ := mul_one _
  · -- 为零
    refine le_of_eq (norm_eq_zero.2 ?_)
    refine vec_zero _ _ _ fun z hz => ?_
    by_contra h3
    have hq : c.1.lev - (d.1.lev + 1) < c.1.lev := by omega
    refine h2 ⟨?_, by unfold mc at h1; omega, h1.1, z, hz, it_src hq h3⟩
    by_contra h4
    rw [Fc_zero h4, it_zero] at h3
    exact h3 rfl
  · rw [norm_zero]; have := kap_nonneg (X := X); unfold Hg; positivity
  · rw [norm_zero]

include O in
lemma Ok.g2_le (d : A.C) {P : Blk} (hP : P ∈ T.Cs) : ‖X.g2 d P‖ ≤ if X.FQ P ≠ 0 ∧ 1 ≤ T.pQ P ∧ (Qh A.L d.1 ∩ Nb A P).Nonempty then
    X.HQ Ce * X.kap ^ (A.J - d.1.lev) * bQ P else 0 := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hn := X.D.n1ρ_ge
  have hK := X.D.Kρ_ge
  have hC := O.Ce1
  have hig : 0 < X.D.ig := X.D.g1
  have h0 := O.bQ0 P
  unfold g2
  split_ifs with h1 h2 h2
  · set q := A.J + 1 - (d.1.lev + 1) with hq
    have e : A.J - d.1.lev = q := by omega
    have hud : (0 : ℝ) < (A.L : ℝ) ^ d.1.lev := by positivity
    have ht : (0 : ℝ) < (A.L : ℝ) ^ A.J := by positivity
    have h4 := O.res (m := q) (i := A.J + 1) (by omega) rfl (by linarith) (by positivity) (O.FQ_bdd hP)
    have h6 := X.D.vec_norm A.odd.pos d.1 (X.D.it A.L (A.J + 1) q (X.FQ P)) (B := 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * X.kap ^ q * (((A.L : ℝ) ^ A.J) ^ (-X.D.Δ) * bQ P))
      (by have := kap_nonneg (X := X); positivity) fun z _ => by
        have := h4 [] (by simp) z (mem_univ _)
        rw [List.length_nil, pow_zero, mul_one] at this
        refine (show |(X.D.it A.L (A.J + 1) q (X.FQ P) : E3 → ℝ) z| ≤ _ from this).trans (le_of_eq ?_)
        have e2 : X.D.Kρ ^ q * ((A.L : ℝ) ^ q)⁻¹ ^ 2 = X.kap ^ q := by unfold kap; rw [mul_pow, inv_pow]; ring
        rw [e2]; ring
    refine h6.trans ?_
    rw [e]
    have h7 : ((A.L : ℝ) ^ d.1.lev) ^ X.D.Δ * ((A.L : ℝ) ^ A.J) ^ (-X.D.Δ) ≤ 1 := by
      rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact Real.rpow_le_rpow hud.le (pow_up (by omega)) (by have := X.D.hΔ; linarith)
    have hk := kap_nonneg (X := X)
    calc _ = X.HQ Ce * X.kap ^ q * bQ P * (((A.L : ℝ) ^ d.1.lev) ^ X.D.Δ * ((A.L : ℝ) ^ A.J) ^ (-X.D.Δ)) := by unfold HQ; field_simp; ring
      _ ≤ X.HQ Ce * X.kap ^ q * bQ P * 1 := mul_le_mul_of_nonneg_left h7 (by unfold HQ; positivity)
      _ = _ := mul_one _
  · refine le_of_eq (norm_eq_zero.2 ?_)
    refine vec_zero _ _ _ fun z hz => ?_
    by_contra h3
    refine h2 ⟨?_, by unfold mQ at h1; omega, z, hz, it_srcQ (by omega) h3⟩
    intro h4
    rw [h4, it_zero] at h3
    exact h3 rfl
  · rw [norm_zero]; have := kap_nonneg (X := X); unfold HQ; positivity
  · rw [norm_zero]

/-! ### 计数 -/

include O in
/-- 给定 `d`，更粗的某层中碰到它的源 `≤ L³` 个。 -/
lemma Ok.cnt_c (E : Finset A.C) (d : A.C) (i : ℕ) :
    (((E.filter fun c => d.1.lev < c.1.lev ∧ (Qh A.L d.1 ∩ Sq A.L c.1).Nonempty).filter fun c => c.1.lev = i).card : ℝ) ≤ (A.L : ℝ) ^ 3 := by
  have hL := Lpos (A := A)
  have h3 : (2 * A.r + 4 : ℝ) ≤ A.L := by exact_mod_cast A.r_le
  refine cnt_near _ i (ct A.L d.1) (d := (A.r + 1) * (A.L : ℝ) ^ i) (by positivity) (fun c hc => ?_) (by nlinarith [pow_pos hL i])
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
  obtain ⟨_, h4, z, hz1, hz2⟩ := Finset.mem_filter.1 h1
  refine ⟨h2, fun k => ?_⟩
  have h5 := (hz2 k).trans (O.Sq_r c.1)
  have h6 := Qh_dist hz1 k
  have h7 := pow_up (A := A) h4.le
  rw [h2] at h5 h7
  rw [abs_sub_comm] at h5
  exact (abs_sub_le _ (z k) _).trans (by simp only [ct]; linarith)

include O in
/-- 给定 `c`，更细的第 `j` 层中碰到它的胞腔的个数。 -/
lemma Ok.cnt_d (E : Finset A.C) (c : A.C) (j : ℕ) (hj : j < c.1.lev) :
    (((E.filter fun d => d.1.lev < c.1.lev ∧ (Qh A.L d.1 ∩ Sq A.L c.1).Nonempty).filter fun d => d.1.lev = j).card : ℝ) ≤ ((A.L : ℝ) ^ (c.1.lev - j + 1)) ^ 3 := by
  have hL := Lpos (A := A)
  have h3 : (2 * A.r + 4 : ℝ) ≤ A.L := by exact_mod_cast A.r_le
  have e : (A.L : ℝ) ^ c.1.lev = (A.L : ℝ) ^ (c.1.lev - j) * (A.L : ℝ) ^ j := by rw [← pow_add]; congr 1; omega
  have hq : (0 : ℝ) < (A.L : ℝ) ^ j := by positivity
  have h1 : (1 : ℝ) ≤ (A.L : ℝ) ^ (c.1.lev - j) := one_le_pow₀ (by have := L180 (A := A); linarith)
  refine cnt_near _ j (ct A.L c.1) (d := (A.r + 1 / 2) * (A.L : ℝ) ^ c.1.lev + (A.L : ℝ) ^ j / 2) (by positivity) (fun d hd => ?_) ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hd
    obtain ⟨_, h4, z, hz1, hz2⟩ := Finset.mem_filter.1 h1
    refine ⟨h2, fun k => ?_⟩
    have h5 := (hz2 k).trans (O.Sq_r c.1)
    have h6 := Qh_dist hz1 k
    rw [h2, abs_sub_comm] at h6
    exact (abs_sub_le _ (z k) _).trans (by simp only [ct]; linarith)
  · rw [e, pow_succ]
    set M := (A.L : ℝ) ^ (c.1.lev - j)
    have h4 : (2 * A.r + 1) * M + 2 ≤ M * A.L := by nlinarith
    nlinarith

/-- 给定 `d`，碰到它的 `L^J`-块的个数。 -/
lemma cnt_P (d : A.C) : (((T.Cs.filter fun P => (Qh A.L d.1 ∩ Nb A P).Nonempty).card : ℕ) : ℝ) ≤ (3 * (A.L : ℝ)) ^ 3 := by
  have hL := L180 (A := A)
  have hq : (0 : ℝ) < (A.L : ℝ) ^ A.J := by positivity
  set F := T.Cs.filter fun P => (Qh A.L d.1 ∩ Nb A P).Nonempty with hF
  have h1 : F.card = (F.image fun P => P.pos).card := by
    refine (Finset.card_image_of_injOn fun c hc d hd h => ?_).symm
    exact Blk.ext ((T.Cs_lev _ (Finset.mem_filter.1 hc).1).trans (T.Cs_lev _ (Finset.mem_filter.1 hd).1).symm) h
  rw [h1]
  have h2 := card_pos (y := ct A.L d.1) hq (by positivity : (0 : ℝ) ≤ (A.L + 3 / 2) * (A.L : ℝ) ^ A.J) (F.image fun P => P.pos) fun a ha k => by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨h3, z, h4, h5⟩ := Finset.mem_filter.1 hP
    have h6 := h5 k
    have h7 := Qh_dist h4 k
    have h8 := pow_up (A := A) (A.Cl_lev _ d.2)
    rw [abs_sub_comm] at h6
    have h9 := (abs_sub_le (ctr A.L P k : ℝ) (z k) (ctr A.L d.1 k)).trans (add_le_add h6 h7)
    rw [pow_succ] at h9
    have h10 : |(ctr A.L P k : ℝ) - ctr A.L d.1 k| ≤ (A.L + 3 / 2) * (A.L : ℝ) ^ A.J := by linarith
    simpa [ctr, T.Cs_lev _ h3, ct] using h10
  refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
  have e : 2 * ((A.L + 3 / 2) * (A.L : ℝ) ^ A.J) / (A.L : ℝ) ^ A.J = 2 * A.L + 3 := by field_simp
  rw [e]; linarith

/-- 给定 `P`，第 `j` 层中碰到它的胞腔的个数。 -/
lemma cnt_dP (E : Finset A.C) {P : Blk} (hP : P ∈ T.Cs) (j : ℕ) (hj : j ≤ A.J) :
    (((E.filter fun d => (Qh A.L d.1 ∩ Nb A P).Nonempty).filter fun d => d.1.lev = j).card : ℝ) ≤ (3 * (A.L : ℝ) * (A.L : ℝ) ^ (A.J - j)) ^ 3 := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have e : (A.L : ℝ) ^ A.J = (A.L : ℝ) ^ (A.J - j) * (A.L : ℝ) ^ j := by rw [← pow_add]; congr 1; omega
  have hq : (0 : ℝ) < (A.L : ℝ) ^ j := by positivity
  have h1 : (1 : ℝ) ≤ (A.L : ℝ) ^ (A.J - j) := one_le_pow₀ (by linarith)
  refine cnt_near _ j (ct A.L P) (d := (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1) + (A.L : ℝ) ^ j / 2) (by positivity) (fun d hd => ?_) ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hd
    obtain ⟨_, z, hz1, hz2⟩ := Finset.mem_filter.1 h1
    refine ⟨h2, fun k => ?_⟩
    have h5 := hz2 k
    have h6 := Qh_dist hz1 k
    rw [h2, abs_sub_comm] at h6
    exact (abs_sub_le _ (z k) _).trans (by simp only [ct]; linarith)
  · rw [pow_succ, e]
    set M := (A.L : ℝ) ^ (A.J - j)
    have h4 : 2 * M + 2 * M * A.L + 2 ≤ 3 * A.L * M := by nlinarith
    nlinarith

/-! ### 求和 -/

/-- 补偿的能量的常数。 -/
noncomputable def CGg (X : Cpt A T) (Ce : ℝ) : ℝ := 2 * (4 * (A.L : ℝ) ^ 9 * X.Hg ^ 2 + (3 * (A.L : ℝ)) ^ 3 * (54 * (A.L : ℝ) ^ 3) * X.HQ Ce ^ 2)

include O in
/-- **引理 15.9(a)。** -/
theorem Ok.g_sum (hS : S.nxt = A.nxt) : ∑ d ∈ Ef S σ, ‖X.gv (pre S σ d) σ d‖ ^ 2 ≤
    X.CGg Ce * (∑ c ∈ (Ef S σ).filter (fun c => X.Rg c.1 ∧ 1 ≤ A.p c.1 (σ c)), X.D.om A.L (N + 2) c.1 (σ c).1 ^ 2 +
      ∑ P ∈ T.Cs.filter (fun P => X.FQ P ≠ 0 ∧ 1 ≤ T.pQ P), bQ P ^ 2) := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hk := kap_nonneg (X := X)
  have hkn := O.kap_num
  set E := Ef S σ with hE
  set E' := E.filter (fun c => X.Rg c.1 ∧ 1 ≤ A.p c.1 (σ c)) with hE'
  set P' := T.Cs.filter (fun P => X.FQ P ≠ 0 ∧ 1 ≤ T.pQ P) with hP'
  -- 三角不等式
  have h1 : ∀ d ∈ E, ‖X.gv (pre S σ d) σ d‖ ^ 2 ≤ 2 * (∑ c ∈ E', ‖X.g1 d c (σ c)‖) ^ 2 + 2 * (∑ P ∈ P', ‖X.g2 d P‖) ^ 2 := fun d hd => by
    have h2 : ‖X.gv (pre S σ d) σ d‖ ≤ ∑ c ∈ E', ‖X.g1 d c (σ c)‖ + ∑ P ∈ P', ‖X.g2 d P‖ := by
      rw [gv, norm_neg, X.g1_pre hS hd]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans (le_of_eq ?_)
        rw [hE', Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs with h
        · rfl
        · have := O.g1_le d c (σ c)
          rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩] at this
          exact le_antisymm this (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (le_of_eq ?_)
        rw [hP', Finset.sum_filter]
        refine Finset.sum_congr rfl fun P hP => ?_
        split_ifs with h
        · rfl
        · have := O.g2_le d hP
          rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩] at this
          exact le_antisymm this (norm_nonneg _)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (∑ c ∈ E', ‖X.g1 d c (σ c)‖ - ∑ P ∈ P', ‖X.g2 d P‖)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- 胞腔
  have s1 : ∑ d ∈ E, (∑ c ∈ E', ‖X.g1 d c (σ c)‖) ^ 2 ≤ 2 * (A.L : ℝ) ^ 3 * (2 * (A.L : ℝ) ^ 6 * X.Hg ^ 2) * ∑ c ∈ E', X.D.om A.L (N + 2) c.1 (σ c).1 ^ 2 := by
    set Nd : A.C → A.C → Prop := fun d c => d.1.lev < c.1.lev ∧ (Qh A.L d.1 ∩ Sq A.L c.1).Nonempty with hNd
    refine schur E E' _ (fun d c => if Nd d c then (2 : ℝ)⁻¹ ^ (c.1.lev - 1 - d.1.lev) else 0)
      (fun d c => if Nd d c then X.Hg ^ 2 * (2 * X.kap ^ 2) ^ (c.1.lev - 1 - d.1.lev) else 0) (fun c => X.D.om A.L (N + 2) c.1 (σ c).1) (by positivity)
      (fun d _ c _ => by split_ifs <;> positivity) (fun d _ c _ => by split_ifs <;> positivity) (fun d _ c hc => ?_) (fun d _ => ?_) (fun c _ => ?_)
    · have h2 := O.g1_le d c (σ c)
      obtain ⟨_, h3, h4⟩ := Finset.mem_filter.1 hc
      by_cases h5 : Nd d c
      · rw [if_pos ⟨h3, h4, h5⟩] at h2
        rw [if_pos h5, if_pos h5]
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)
        set q := c.1.lev - 1 - d.1.lev
        have e : (2 : ℝ)⁻¹ ^ q * (2 * X.kap ^ 2) ^ q = X.kap ^ q * X.kap ^ q := by rw [← mul_pow, ← mul_pow]; congr 1; ring
        calc _ = X.Hg ^ 2 * (X.kap ^ q * X.kap ^ q) * X.D.om A.L (N + 2) c.1 (σ c).1 ^ 2 := by ring
          _ = _ := by rw [← e]; ring
      · rw [if_neg fun h => h5 h.2.2] at h2
        rw [le_antisymm h2 (norm_nonneg _), if_neg h5]; simp
    · rw [← Finset.sum_filter]
      have h2 := sum_by_lev (E'.filter fun c => Nd d c) (fun i => (2 : ℝ)⁻¹ ^ (i - 1 - d.1.lev)) (fun i => by positivity) (fun _ => (A.L : ℝ) ^ 3)
        (Finset.Icc (d.1.lev + 1) A.J) (fun c hc => Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hc).2.1, A.Cl_lev _ c.2⟩) fun i _ => O.cnt_c E' d i
      refine h2.trans ?_
      rw [← Finset.mul_sum, mul_comm (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h3 : ∑ i ∈ Finset.Icc (d.1.lev + 1) A.J, (2 : ℝ)⁻¹ ^ (i - 1 - d.1.lev) = ∑ q ∈ (Finset.Icc (d.1.lev + 1) A.J).image (fun i => i - 1 - d.1.lev), (2 : ℝ)⁻¹ ^ q := by
        refine (Finset.sum_image fun a ha b hb h => ?_).symm
        have h4 := (Finset.mem_Icc.1 ha).1; have h5 := (Finset.mem_Icc.1 hb).1
        omega
      rw [h3]
      have h4 := sum_le_hasSum (f := fun q : ℕ => (2 : ℝ)⁻¹ ^ q) ((Finset.Icc (d.1.lev + 1) A.J).image (fun i => i - 1 - d.1.lev))
        (fun q _ => (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ q)) (hasSum_geometric_of_lt_one (by norm_num) (by norm_num))
      exact h4.trans (by norm_num)
    · rw [← Finset.sum_filter]
      have h2 := sum_by_lev (E.filter fun d => Nd d c) (fun j => X.Hg ^ 2 * (2 * X.kap ^ 2) ^ (c.1.lev - 1 - j)) (fun j => by positivity) (fun j => ((A.L : ℝ) ^ (c.1.lev - j + 1)) ^ 3)
        (Finset.range c.1.lev) (fun d hd => Finset.mem_range.2 (Finset.mem_filter.1 hd).2.1) fun j hj => O.cnt_d E c j (Finset.mem_range.1 hj)
      refine h2.trans ?_
      have h3 : ∀ j ∈ Finset.range c.1.lev, ((A.L : ℝ) ^ (c.1.lev - j + 1)) ^ 3 * (X.Hg ^ 2 * (2 * X.kap ^ 2) ^ (c.1.lev - 1 - j)) =
          (A.L : ℝ) ^ 6 * X.Hg ^ 2 * (2 * X.kap ^ 2 * (A.L : ℝ) ^ 3) ^ (c.1.lev - 1 - j) := fun j hj => by
        have hj' := Finset.mem_range.1 hj
        have e : c.1.lev - j + 1 = (c.1.lev - 1 - j) + 2 := by omega
        rw [e, mul_pow _ ((A.L : ℝ) ^ 3), pow_add]; ring
      rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]
      have h4 := geo_rev (by positivity) hkn c.1.lev
      calc _ ≤ (A.L : ℝ) ^ 6 * X.Hg ^ 2 * 2 := by gcongr
        _ = _ := by ring
  -- 最粗的场
  have s2 : ∑ d ∈ E, (∑ P ∈ P', ‖X.g2 d P‖) ^ 2 ≤ (3 * (A.L : ℝ)) ^ 3 * (54 * (A.L : ℝ) ^ 3 * X.HQ Ce ^ 2) * ∑ P ∈ P', bQ P ^ 2 := by
    refine schur E P' _ (fun d P => if (Qh A.L d.1 ∩ Nb A P).Nonempty then 1 else 0)
      (fun d P => if (Qh A.L d.1 ∩ Nb A P).Nonempty then X.HQ Ce ^ 2 * (X.kap ^ 2) ^ (A.J - d.1.lev) else 0) bQ (by positivity)
      (fun d _ P _ => by split_ifs <;> positivity) (fun d _ P _ => by split_ifs <;> positivity) (fun d _ P hP => ?_) (fun d _ => ?_) (fun P hP => ?_)
    · obtain ⟨h6, h3, h4⟩ := Finset.mem_filter.1 hP
      have h2 := O.g2_le d h6
      by_cases h5 : (Qh A.L d.1 ∩ Nb A P).Nonempty
      · rw [if_pos ⟨h3, h4, h5⟩] at h2
        rw [if_pos h5, if_pos h5]
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)
        rw [← pow_mul, mul_comm 2]; ring
      · rw [if_neg fun h => h5 h.2.2] at h2
        rw [le_antisymm h2 (norm_nonneg _), if_neg h5]; simp
    · rw [Finset.sum_boole]
      refine le_trans ?_ (cnt_P (T := T) d)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    · have hPC := (Finset.mem_filter.1 hP).1
      rw [← Finset.sum_filter]
      have h2 := sum_by_lev (E.filter fun d => (Qh A.L d.1 ∩ Nb A P).Nonempty) (fun j => X.HQ Ce ^ 2 * (X.kap ^ 2) ^ (A.J - j)) (fun j => by positivity)
        (fun j => (3 * (A.L : ℝ) * (A.L : ℝ) ^ (A.J - j)) ^ 3)
        (Finset.range (A.J + 1)) (fun d _ => Finset.mem_range.2 (Nat.lt_succ_of_le (A.Cl_lev _ d.2))) fun j hj => cnt_dP E hPC j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      refine h2.trans ?_
      have h3 : ∀ j ∈ Finset.range (A.J + 1), (3 * (A.L : ℝ) * (A.L : ℝ) ^ (A.J - j)) ^ 3 * (X.HQ Ce ^ 2 * (X.kap ^ 2) ^ (A.J - j)) =
          27 * (A.L : ℝ) ^ 3 * X.HQ Ce ^ 2 * (X.kap ^ 2 * (A.L : ℝ) ^ 3) ^ (A.J + 1 - 1 - j) := fun j _ => by
        rw [Nat.add_sub_cancel, mul_pow _ ((A.L : ℝ) ^ 3)]; ring
      rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]
      have h4 := geo_rev (r := X.kap ^ 2 * (A.L : ℝ) ^ 3) (by positivity) (by nlinarith [mul_nonneg (sq_nonneg X.kap) (pow_nonneg hL.le 3)]) (A.J + 1)
      calc _ ≤ 27 * (A.L : ℝ) ^ 3 * X.HQ Ce ^ 2 * 2 := by gcongr
        _ = _ := by ring
  have t1 : 0 ≤ ∑ c ∈ E', X.D.om A.L (N + 2) c.1 (σ c).1 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have t2 : 0 ≤ ∑ P ∈ P', bQ P ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set U := ∑ c ∈ E', X.D.om A.L (N + 2) c.1 (σ c).1 ^ 2
  set V := ∑ P ∈ P', bQ P ^ 2
  have r1 : 0 ≤ 4 * (A.L : ℝ) ^ 9 * X.Hg ^ 2 * V := by positivity
  have r2 : 0 ≤ (3 * (A.L : ℝ)) ^ 3 * (54 * (A.L : ℝ) ^ 3) * X.HQ Ce ^ 2 * U := by positivity
  unfold CGg
  calc _ ≤ 2 * (2 * (A.L : ℝ) ^ 3 * (2 * (A.L : ℝ) ^ 6 * X.Hg ^ 2) * U) + 2 * ((3 * (A.L : ℝ)) ^ 3 * (54 * (A.L : ℝ) ^ 3 * X.HQ Ce ^ 2) * V) := by linarith
    _ ≤ 2 * (2 * (A.L : ℝ) ^ 3 * (2 * (A.L : ℝ) ^ 6 * X.Hg ^ 2) * U) + 2 * ((3 * (A.L : ℝ)) ^ 3 * (54 * (A.L : ℝ) ^ 3 * X.HQ Ce ^ 2) * V) +
        2 * (4 * (A.L : ℝ) ^ 9 * X.Hg ^ 2 * V + (3 * (A.L : ℝ)) ^ 3 * (54 * (A.L : ℝ) ^ 3) * X.HQ Ce ^ 2 * U) := by linarith
    _ = _ := by ring

end

end Cpt

end FC

end Flow

end ConformalPhi4
