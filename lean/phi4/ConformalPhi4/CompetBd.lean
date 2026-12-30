/-
引理 15.9(b) 的估计，第一部分：各个源与余项的逐点界。

* `Fc_bdd`、`Gc_bdd`：`|∂^l F_c| ≤ 3 (L^{i+1}/w) ω_c u^{-Δ} (2/u)^{|l|}`；
* `Rc_bdd`：余项 `it (F_c)` 再乘 `K^m L^{-2m}`；
* `FQ_bdd`、`RQ_bdd`：最粗的场的源；
* `Sq`、`Sq_infl`、`cnt_Sq`：支集，碰到一点的胞腔每层 `≤ L³` 个。
-/
import ConformalPhi4.Compet2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD

/-- `Q` 的闭方体。 -/
def Cq (L : ℕ) (Q : Blk) : Set E3 := {x | ∀ k, |x k - ctr L Q k| ≤ (L : ℝ) ^ Q.lev / 2}

/-- 层 `i` 的源与它的余项的支集。 -/
def Sq (L : ℕ) (c : Blk) : Set E3 := {x | ∀ k, |x k - ctr L c k| ≤ Rc L c.lev + (L : ℝ) ^ c.lev}

lemma closed_box (z : Fin 3 → ℝ) (d : ℝ) : IsClosed {x : E3 | ∀ k, |x k - z k| ≤ d} := by
  have : {x : E3 | ∀ k, |x k - z k| ≤ d} = ⋂ k, {x : E3 | |x k - z k| ≤ d} := by ext x; simp
  rw [this]
  exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const

lemma Sq_closed (L : ℕ) (c : Blk) : IsClosed (Sq L c) := closed_box (fun k => (ctr L c k : ℝ)) _
lemma Cq_closed (L : ℕ) (c : Blk) : IsClosed (Cq L c) := closed_box (fun k => (ctr L c k : ℝ)) _

lemma pw_one1 : ∀ (l : List (Fin 3)) (ν : Fin 3), pw (ν :: l) one1 = 0 := by
  have hpd : ∀ ν, pd ν one1 = 0 := fun ν => by ext y; rw [pd_apply]; show fderiv ℝ (fun _ : E3 => (1 : ℝ)) y _ = 0; simp
  intro l
  induction l using List.reverseRecOn with
  | nil => exact hpd
  | append_singleton l' ν' _ =>
    intro ν
    rw [← List.cons_append, pw_append, show pw [ν'] one1 = pd ν' one1 from rfl, hpd, map_zero]

/-- 截断函数在距离 `d` 内的变化。 -/
lemma osc {a : Sm} {lam : ℝ} (h : Bdd univ 1 1 lam a) (x y : E3) : |(a : E3 → ℝ) y - (a : E3 → ℝ) x| ≤ 3 * lam * ‖y - x‖ := by
  refine lip_pd a (fun ν z => ?_) x y
  have := h [ν] (by simp) z (mem_univ _)
  simpa using this

/-- 差 `a(z) - a` 在 `z` 的 `d` 邻域中的几何型的界。 -/
lemma osc_bdd {a : Sm} {w u d : ℝ} {n : ℕ} (hw : 0 < w) (hu : 0 < u) (huw : u ≤ w) (hud : u ≤ d) (hn : 1 ≤ n) (h : Bdd univ n 1 w⁻¹ a) (z : E3) {U : Set E3}
    (hU : ∀ x ∈ U, ‖x - z‖ ≤ d) : Bdd U n (3 * (d / w)) u⁻¹ ((a : E3 → ℝ) z • one1 - a) := fun l hl x hx => by
  rcases l with _ | ⟨ν, l⟩
  · show |(a : E3 → ℝ) z * 1 - (a : E3 → ℝ) x| ≤ _
    rw [mul_one, abs_sub_comm]
    refine (osc (h.mono subset_rfl hn le_rfl zero_le_one (inv_nonneg.2 hw.le) le_rfl) z x).trans ?_
    have := hU x hx
    calc 3 * w⁻¹ * ‖x - z‖ ≤ 3 * w⁻¹ * d := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by simp only [List.length_nil, pow_zero, mul_one]; field_simp
  · have e : pw (ν :: l) ((a : E3 → ℝ) z • one1 - a) = -pw (ν :: l) a := by
      rw [map_sub, map_smul, pw_one1, smul_zero, zero_sub]
    rw [e]
    show |-(pw (ν :: l) a : E3 → ℝ) x| ≤ _
    rw [abs_neg]
    refine (h _ hl x (mem_univ _)).trans ?_
    have h1 : w⁻¹ = (u / w) * u⁻¹ := by field_simp
    have h2 : (u / w) ^ (ν :: l).length ≤ u / w := by
      rw [List.length_cons]
      calc (u / w) ^ (l.length + 1) ≤ (u / w) ^ 1 := pow_le_pow_of_le_one (by positivity) ((div_le_one hw).2 huw) (by omega)
        _ = _ := pow_one _
    rw [one_mul, h1, mul_pow]
    refine mul_le_mul_of_nonneg_right (h2.trans ?_) (by positivity)
    have : u / w ≤ d / w := div_le_div_of_nonneg_right hud hw.le
    have : 0 ≤ d / w := by have := hu.le.trans hud; positivity
    linarith

namespace Cpt

variable {A : Alg} {T : A.Sta} (X : Cpt A T)

open Classical in
section

/-- 估计用到的条件。 -/
structure Ok (N : ℕ) (w ϱ Ce : ℝ) (bQ : Blk → ℝ) : Prop where
  Δ1 : 7 / 10 ≤ X.D.Δ
  LK : (2 * X.D.Kρ) ^ 5 ≤ A.L
  r1 : A.L + 8 ≤ 4 * A.r
  w1 : (A.L : ℝ) ^ (A.J + 1) ≤ w
  ϱ1 : 1 ≤ ϱ
  Ce1 : 1 ≤ Ce
  a_bd : Bdd univ (N + 2) 1 w⁻¹ X.a
  b_bd : Bdd univ (N + 2) 1 w⁻¹ X.b
  om1 : ∀ c ∈ A.Cl, ∀ y, X.D.om A.L (N + 2) c y.1 ≤ ϱ * (A.L : ℝ) ^ (5 / 3 * (A.p c y : ℝ))
  om2 : ∀ c ∈ A.Cl, ∀ y, X.D.om A.L (N + 2) c y.2 ≤ ϱ * (A.L : ℝ) ^ ((A.p c y : ℝ) / 2)
  et_bd : ∀ Q, Bdd univ (N + 2) Ce ((A.L : ℝ) ^ A.J)⁻¹ (X.et Q)
  bQ0 : ∀ Q, 0 ≤ bQ Q
  B_bd : ∀ Q ∈ T.Cs, Bdd {x | ∀ k, |x k - ctr A.L Q k| ≤ (A.L : ℝ) ^ A.J} (N + 2) (((A.L : ℝ) ^ A.J) ^ (-X.D.Δ) * bQ Q) ((A.L : ℝ) ^ A.J)⁻¹ X.B
  bQ1 : ∀ Q ∈ T.Cs, bQ Q ≤ ϱ * (A.L : ℝ) ^ (5 / 3 * (T.pQ Q : ℝ))
  Cs_big : ∀ P : Blk, P.lev = A.J → (∃ x ∈ Cq A.L P, ∀ k, 2 * |x k| ≤ T.ρ₀) → P ∈ T.Cs

variable {X} {N : ℕ} {w ϱ Ce : ℝ} {bQ : Blk → ℝ} (O : X.Ok N w ϱ Ce bQ)

include O

lemma Ok.w0 : 0 < w := lt_of_lt_of_le (by have := Lpos (A := A); positivity) O.w1

/-- `K ≤ L^{1/5}/2`。 -/
lemma Ok.K_le : X.D.Kρ ≤ (A.L : ℝ) ^ (1 / 5 : ℝ) / 2 := by
  have hK := X.D.Kρ_ge
  have h1 := Real.rpow_le_rpow (by positivity) O.LK (by norm_num : (0 : ℝ) ≤ 1 / 5)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
  norm_num at h1
  norm_num
  linarith

omit O in
/-- 块的中心到 `Bc` 中的点的距离。 -/
lemma Bc_ct {c : Blk} {x : E3} (hx : x ∈ Bc A.L c) : ‖x - ct A.L c‖ ≤ (A.L : ℝ) ^ (c.lev + 1) := by
  have h1 := Bc_iff.1 hx
  have h2 := Rc2 (A := A) c.lev
  have h3 := Rc_pos (L := A.L) c.lev
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun k => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact (h1 k).trans (by linarith)

/-- `(a_c - a) I_c ξ` 的界。 -/
lemma Ok.src {a : Sm} (ha : Bdd univ (N + 2) 1 w⁻¹ a) {c : Blk} (hc : c ∈ A.Cl) (ξ : Xc) :
    Bdd univ (N + 2) (3 * ((A.L : ℝ) ^ (c.lev + 1) / w) * (uu A.L c ^ (-X.D.Δ) * X.D.om A.L (N + 2) c ξ)) (2 * (uu A.L c)⁻¹)
      (ml ((a : E3 → ℝ) (ct A.L c) • one1 - a) (X.D.Ic A.L c ξ)) := by
  have hL := Lpos (A := A)
  have hu : 0 < uu A.L c := by positivity
  have hw := O.w0
  have h0 := X.D.om_nonneg (L := A.L) (N + 2) c ξ
  have hcl : IsClosed (Bc A.L c) := (Bc_cpt c).isClosed
  have h1 := (X.D.om_bd (L := A.L) A.odd.pos (N + 2) c ξ).mono (subset_univ (Bc A.L c)) le_rfl le_rfl (by positivity) (by positivity) le_rfl
  have hl := A.Cl_lev c hc
  have h2 := osc_bdd (u := uu A.L c) (d := (A.L : ℝ) ^ (c.lev + 1)) hw hu ((pow_up (by omega)).trans O.w1) (pow_up (by omega)) (by omega) ha (ct A.L c) (U := Bc A.L c) fun x hx => Bc_ct hx
  have h3 := Bdd.mul (by positivity) (by positivity) (by positivity) (by positivity) h2 h1
  rw [← two_mul] at h3
  refine Bdd.of_supp hcl (by positivity) (by positivity) (fun x hx => ?_) h3
  show _ * (X.D.Ic A.L c ξ : E3 → ℝ) x = 0
  rw [X.D.Ic_supp A.odd.pos c ξ hx, mul_zero]

/-- 余项的几何因子，`m ≤ i - 1`。 -/
lemma Ok.res {i m : ℕ} (hm : m ≤ i - 1) {B u s : ℝ} (hu : u = (A.L : ℝ) ^ i) (hs : 1 ≤ s) (hB : 0 ≤ B) {f : Sm} (hf : Bdd univ (N + 2) B (2 * u⁻¹ * s) f) :
    Bdd univ N (36 * n1 X.D.ρ * s ^ 2 * (X.D.Kρ ^ m * ((A.L : ℝ) ^ m)⁻¹ ^ 2) * B) (2 * u⁻¹ * s) (X.D.it A.L i m f) := by
  have hL := Lpos (A := A)
  have hu0 : 0 < u := by rw [hu]; positivity
  have hn := X.D.n1ρ_ge
  have hK := X.D.Kρ_ge
  rcases m with _ | q
  · refine hf.mono subset_rfl (by omega) ?_ hB (by positivity) le_rfl
    rw [pow_zero, pow_zero, inv_one, one_pow, mul_one, mul_one]
    have h1 : 1 ≤ s ^ 2 := one_le_pow₀ hs
    have h2 : 1 ≤ 36 * n1 X.D.ρ * s ^ 2 := by nlinarith
    nlinarith
  · have h1 := X.D.it_res (L := A.L) (by have := A.large; omega) i hB (by positivity) hf (q := q) (by omega)
    refine h1.mono subset_rfl le_rfl ?_ (by positivity) (by positivity) le_rfl
    have e : (A.L : ℝ) ^ (i - (q + 1)) * (2 * u⁻¹ * s) = 2 * ((A.L : ℝ) ^ (q + 1))⁻¹ * s := by
      have : u = (A.L : ℝ) ^ (i - (q + 1)) * (A.L : ℝ) ^ (q + 1) := by rw [hu, ← pow_add]; congr 1; omega
      rw [this]; field_simp
    rw [e, mul_pow, mul_pow, pow_succ (X.D.Kρ)]
    have h2 : X.D.Kρ ^ q ≤ X.D.Kρ ^ q * X.D.Kρ := le_mul_of_one_le_right (by positivity) (by linarith)
    calc _ = 36 * n1 X.D.ρ * s ^ 2 * (X.D.Kρ ^ q * ((A.L : ℝ) ^ (q + 1))⁻¹ ^ 2) * B := by ring
      _ ≤ _ := by gcongr

/-- 胞腔的余项。 -/
lemma Ok.Rc_bdd {c : A.C} (y : Yc) : Bdd univ N (36 * n1 X.D.ρ * (X.D.Kρ ^ mc c y * ((A.L : ℝ) ^ mc c y)⁻¹ ^ 2) *
    (3 * ((A.L : ℝ) ^ (c.1.lev + 1) / w) * (uu A.L c.1 ^ (-X.D.Δ) * X.D.om A.L (N + 2) c.1 y.1))) (2 * (uu A.L c.1)⁻¹)
      (X.D.it A.L c.1.lev (mc c y) (X.Fc c.1 y.1)) := by
  have hL := Lpos (A := A)
  have hw := O.w0
  have h0 := X.D.om_nonneg (L := A.L) (N + 2) c.1 y.1
  have h1 : Bdd univ (N + 2) (3 * ((A.L : ℝ) ^ (c.1.lev + 1) / w) * (uu A.L c.1 ^ (-X.D.Δ) * X.D.om A.L (N + 2) c.1 y.1)) (2 * (uu A.L c.1)⁻¹ * 1) (X.Fc c.1 y.1) := by
    rw [mul_one]; exact O.src O.a_bd c.2 y.1
  have := O.res (m := mc c y) (min_le_right _ _) rfl (le_refl (1 : ℝ)) (by positivity) h1
  simpa only [mul_one, one_pow] using this

/-- 最粗的场的源。 -/
lemma Ok.FQ_bdd {Q : Blk} (hQ : Q ∈ T.Cs) : Bdd univ (N + 2) (2 * Ce * (((A.L : ℝ) ^ A.J) ^ (-X.D.Δ) * bQ Q)) (2 * ((A.L : ℝ) ^ (A.J + 1))⁻¹ * (2 * A.L)) (X.FQ Q) := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hw := O.w0
  have hb := O.bQ0 Q
  have hC := O.Ce1
  have ht : (0 : ℝ) < (A.L : ℝ) ^ A.J := by positivity
  have htw : w⁻¹ ≤ ((A.L : ℝ) ^ A.J)⁻¹ := inv_anti₀ ht ((pow_up (by omega)).trans O.w1)
  have h1 : Bdd univ (N + 2) 2 ((A.L : ℝ) ^ A.J)⁻¹ (one1 - X.a) := by
    have h2 : Bdd univ (N + 2) 1 ((A.L : ℝ) ^ A.J)⁻¹ one1 := fun l hl x _ => by
      rcases l with _ | ⟨ν, l⟩
      · show |(1 : ℝ)| ≤ _; simp
      · rw [pw_one1]; show |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    have := h2.sub (O.a_bd.mono subset_rfl le_rfl le_rfl zero_le_one (inv_nonneg.2 hw.le) htw)
    norm_num at this; exact this
  set R : Set E3 := {x | ∀ k, |x k - ctr A.L Q k| ≤ (A.L : ℝ) ^ A.J} with hR
  have hRc : IsClosed R := closed_box (fun k => (ctr A.L Q k : ℝ)) _
  have h2 := Bdd.mul (by positivity) (by positivity) (by positivity) (by positivity) (h1.mono (subset_univ R) le_rfl le_rfl (by norm_num) (by positivity) le_rfl)
    (Bdd.mul (by positivity) (by positivity) (by positivity) (by positivity) ((O.et_bd Q).mono (subset_univ R) le_rfl le_rfl (by positivity) (by positivity) le_rfl) (O.B_bd Q hQ))
  refine (Bdd.of_supp hRc (by positivity) (by positivity) (fun x hx => ?_) h2).mono subset_rfl le_rfl (le_of_eq (by ring)) (by positivity) (by positivity) ?_
  · show _ * ((X.et Q : E3 → ℝ) x * _) = 0
    by_cases h : (X.et Q : E3 → ℝ) x = 0
    · rw [h, zero_mul, mul_zero]
    · exact absurd (X.et_supp Q x h) hx
  · have e : 2 * ((A.L : ℝ) ^ (A.J + 1))⁻¹ * (2 * A.L) = 4 * ((A.L : ℝ) ^ A.J)⁻¹ := by rw [pow_succ]; field_simp; ring
    rw [e]
    have : 0 ≤ ((A.L : ℝ) ^ A.J)⁻¹ := by positivity
    linarith

/-- 最粗的场的余项。 -/
lemma Ok.RQ_bdd {Q : Blk} (hQ : Q ∈ T.Cs) : Bdd univ N (36 * n1 X.D.ρ * (2 * A.L) ^ 2 * (X.D.Kρ ^ mQ T Q * ((A.L : ℝ) ^ mQ T Q)⁻¹ ^ 2) *
    (2 * Ce * (((A.L : ℝ) ^ A.J) ^ (-X.D.Δ) * bQ Q))) (2 * ((A.L : ℝ) ^ (A.J + 1))⁻¹ * (2 * A.L)) (X.D.it A.L (A.J + 1) (mQ T Q) (X.FQ Q)) := by
  have hL := L180 (A := A)
  have hb := O.bQ0 Q
  have hC := O.Ce1
  exact O.res (min_le_right _ _) rfl (by linarith) (by positivity) (O.FQ_bdd hQ)

/-! ### 支集与计数 -/

omit O in
lemma Bc_Sq (c : Blk) : Bc A.L c ⊆ Sq A.L c := fun x hx k => by
  have := Bc_iff.1 hx k
  have h : (0 : ℝ) < (A.L : ℝ) ^ c.lev := by have := Lpos (A := A); positivity
  linarith

omit O in
lemma Rc_supp {c : A.C} (y : Yc) {x : E3} (hx : x ∉ Sq A.L c.1) : (X.D.it A.L c.1.lev (mc c y) (X.Fc c.1 y.1) : E3 → ℝ) x = 0 := by
  by_contra h
  rcases Nat.eq_zero_or_pos c.1.lev with h0 | h0
  · have h1 : mc c y = 0 := by unfold mc; omega
    rw [h1] at h
    exact hx (Bc_Sq _ (X.Fc_near h).1)
  · obtain ⟨z, h1, h2⟩ := X.it_near (q := mc c y) (by unfold mc; omega) h
    refine hx fun k => ?_
    have h3 := Bc_iff.1 (X.Fc_near h1).1 k
    have h4 := (norm_le_pi_norm (z - x) k).trans h2
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h4
    exact (abs_sub_le _ (z k) _).trans (by linarith)

omit O in
lemma Gc_supp {c : A.C} (η : Xc) {x : E3} (hx : x ∉ Sq A.L c.1) : (X.Gc c.1 η : E3 → ℝ) x = 0 := by
  show _ * (X.D.Ic A.L c.1 η : E3 → ℝ) x = 0
  rw [X.D.Ic_supp A.odd.pos c.1 η fun h => hx (Bc_Sq _ h), mul_zero]

omit O in
lemma RQ_supp {Q : Blk} {x : E3} (hx : ¬ ∀ k, |x k - ctr A.L Q k| ≤ (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)) :
    (X.D.it A.L (A.J + 1) (mQ T Q) (X.FQ Q) : E3 → ℝ) x = 0 := by
  by_contra h
  obtain ⟨z, h1, h2⟩ := X.it_near (q := mQ T Q) (by unfold mQ; omega) h
  refine hx fun k => ?_
  have h3 := (X.FQ_near h1).1 k
  have h4 := (norm_le_pi_norm (z - x) k).trans h2
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h4
  exact (abs_sub_le _ (z k) _).trans (by linarith)

/-- `Sq c ⊆` 边长 `(2r+1) L^i` 的方体。 -/
lemma Ok.Sq_r (c : Blk) : Rc A.L c.lev + (A.L : ℝ) ^ c.lev ≤ (A.r + 1 / 2) * (A.L : ℝ) ^ c.lev := by
  have h1 : (A.L : ℝ) + 8 ≤ 4 * A.r := by exact_mod_cast O.r1
  have h2 : (1 : ℝ) ≤ (A.L : ℝ) ^ c.lev := one_le_pow₀ (by have := L180 (A := A); linarith)
  unfold Rc; rw [pow_succ]; nlinarith

/-- 碰到 `Q` 的胞腔影响 `Q`。 -/
lemma Ok.Sq_infl {c Q : Blk} {x : E3} (h : x ∈ Sq A.L c) (hx : x ∈ Cq A.L Q) : A.Infl c Q := fun k => by
  have h1 := (h k).trans (O.Sq_r c)
  have h2 := hx k
  have h3 := abs_sub_le (ctr A.L c k : ℝ) (x k) (ctr A.L Q k)
  rw [abs_sub_comm (ctr A.L c k : ℝ) (x k)] at h3
  have h4 : (2 : ℝ) * |(ctr A.L c k : ℝ) - ctr A.L Q k| ≤ (2 * A.r + 1) * (side A.L c : ℝ) + side A.L Q := by
    have e1 : (side A.L c : ℝ) = (A.L : ℝ) ^ c.lev := by simp [side]
    have e2 : (side A.L Q : ℝ) = (A.L : ℝ) ^ Q.lev := by simp [side]
    rw [e1, e2]; linarith
  exact_mod_cast h4

/-- 每层碰到一点的胞腔 `≤ L³` 个。 -/
lemma Ok.cnt_Sq (E : Finset A.C) (i : ℕ) (x : E3) : (((E.filter fun c => c.1.lev = i ∧ x ∈ Sq A.L c.1).card : ℕ) : ℝ) ≤ (A.L : ℝ) ^ 3 := by
  have hL := Lpos (A := A)
  have hq : (0 : ℝ) < (A.L : ℝ) ^ i := by positivity
  set F := E.filter fun c => c.1.lev = i ∧ x ∈ Sq A.L c.1 with hF
  have h1 : F.card = (F.image fun c => c.1.pos).card := by
    refine (Finset.card_image_of_injOn fun c hc d hd h => Subtype.ext ?_).symm
    have h2 := (Finset.mem_filter.1 hc).2.1; have h3 := (Finset.mem_filter.1 hd).2.1
    exact Blk.ext (h2.trans h3.symm) h
  rw [h1]
  have h2 := card_pos (y := x) hq (by positivity : (0 : ℝ) ≤ (A.r + 1 / 2) * (A.L : ℝ) ^ i) (F.image fun c => c.1.pos) fun a ha k => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨_, h3, h4⟩ := Finset.mem_filter.1 hc
    have h5 := (h4 k).trans (O.Sq_r c.1)
    rw [h3, abs_sub_comm] at h5
    simpa [ctr, h3] using h5
  refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
  have h3 : (2 * A.r + 4 : ℝ) ≤ A.L := by exact_mod_cast A.r_le
  have e : 2 * ((A.r + 1 / 2) * (A.L : ℝ) ^ i) / (A.L : ℝ) ^ i = 2 * A.r + 1 := by field_simp
  rw [e]; linarith

/-- 逐层求和。 -/
lemma Ok.sum_lev (E : Finset A.C) (x : E3) (f : A.C → ℝ) (M : ℕ → ℝ) (h0 : ∀ i, 0 ≤ M i) (h1 : ∀ c ∈ E, x ∉ Sq A.L c.1 → f c = 0)
    (h2 : ∀ c ∈ E, x ∈ Sq A.L c.1 → |f c| ≤ M c.1.lev) : |∑ c ∈ E, f c| ≤ (A.L : ℝ) ^ 3 * ∑ i ∈ Finset.range (A.J + 1), M i := by
  have h3 : ∑ c ∈ E, f c = ∑ i ∈ Finset.range (A.J + 1), ∑ c ∈ E.filter fun c => c.1.lev = i ∧ x ∈ Sq A.L c.1, f c := by
    rw [← Finset.sum_filter_add_sum_filter_not E (fun c => x ∈ Sq A.L c.1), Finset.sum_eq_zero (s := E.filter fun c => ¬ _) fun c hc =>
      h1 c (Finset.mem_filter.1 hc).1 (Finset.mem_filter.1 hc).2, add_zero,
      ← Finset.sum_fiberwise_of_maps_to (s := E.filter fun c => x ∈ Sq A.L c.1) (g := fun c => c.1.lev) (t := Finset.range (A.J + 1)) fun c _ =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (A.Cl_lev _ c.2))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext c; simp only [Finset.mem_filter]; tauto
  rw [h3, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _c ∈ E.filter fun c => c.1.lev = i ∧ x ∈ Sq A.L c.1, M i := Finset.sum_le_sum fun c hc => by
        obtain ⟨h4, h5, h6⟩ := Finset.mem_filter.1 hc
        rw [← h5]; exact h2 c h4 h6
    _ = _ * M i := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (O.cnt_Sq E i x) (h0 i)

end

end Cpt

end FC

end Flow

end ConformalPhi4
