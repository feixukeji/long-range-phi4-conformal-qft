/-
引理 15.9 的代数部分：竞争者的场。

目标是把 `Φ` 换成 `aΦ + bΦ^G`，`a² + b² = 1`，`a = 1` 于区域之外、`a = 0` 于内部，`Φ^G` 是备用噪声的场。
逐个胞腔取 `ω'_c = a_c ξ_c + b_c η_c + g_c`；`g` 用更细的层补偿 `(a_c - a) I_c ξ_c` 与 `(1 - a) B`
（引理 15.8）。`compet_field`：竞争者的场等于 `aΦ + bΦ^G + Err`，`Err` 是显式的余项之和。

* `src_rev`、`srcQ_rev`：补偿用到的胞腔最终都会揭示；
* `src_pre`：补偿 `c` 用到的胞腔都在 `c` 之后揭示（引理 15.3(a)），所以 `g` 是适应的。
-/
import ConformalPhi4.CellField
import ConformalPhi4.CountX

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg

/-- 两个已揭示的胞腔，必有一个先揭示。 -/
lemma preA_total {C : Type*} [Fintype C] [DecidableEq C] {S : Strat C} {σ : C → Yc} {c d : C} (hcd : c ≠ d) : ∀ (n : ℕ) (E : Finset C), c ∉ E → d ∉ E →
    c ∈ S.finA σ n E → d ∈ S.finA σ n E → c ∈ S.preA σ d n E ∨ d ∈ S.preA σ c n E
  | 0, E, hc, _, h1, _ => absurd h1 hc
  | n + 1, E, hc, hd, h1, h2 => by
    rcases h : S.nxt E σ with _ | e
    · rw [finA_none h] at h1; exact absurd h1 hc
    · rw [finA_some h] at h1 h2
      by_cases hce : c = e
      · subst hce
        left; rw [preA_some_ne h (Ne.symm hcd)]
        exact (preA_new n _ h2 (by simp [Ne.symm hcd, hd])).1 (Finset.mem_insert_self _ _)
      · by_cases hde : d = e
        · subst hde
          right; rw [preA_some_ne h hcd]
          exact (preA_new n _ h1 (by simp [hcd, hc])).1 (Finset.mem_insert_self _ _)
        · rw [preA_some_ne h hce, preA_some_ne h hde]
          exact preA_total hcd n _ (by simp [hce, hc]) (by simp [hde, hd]) h1 h2

/-- 常数 1。 -/
noncomputable def one1 : Sm := ⟨fun _ => 1, show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : E3 => (1 : ℝ)) from contDiff_const⟩

lemma one1_ml (f : Sm) : ml one1 f = f := by ext x; exact one_mul _

/-- 平移的方向的坐标。 -/
noncomputable def lsv (v : CD.HW) : LS := ⟨fun k => ⟪fb k, v⟫, (fb_par v).summable⟩

lemma lsv_norm (v : CD.HW) : ‖lsv v‖ = ‖v‖ := by
  have h : ‖lsv v‖ ^ 2 = ‖v‖ ^ 2 := by rw [LS.norm_sq]; exact (fb_par v).tsum_eq
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1 h

/-- 竞争者的数据。 -/
structure Cpt (A : Alg) (T : A.Sta) where
  D : CD
  /-- 最粗的场 -/
  B : Sm
  a : Sm
  b : Sm
  /-- 单位分解 -/
  et : Blk → Sm
  z : E3
  r₂ : ℝ
  ab : ∀ x : E3, (a : E3 → ℝ) x ^ 2 + (b : E3 → ℝ) x ^ 2 = 1
  b1 : ∀ x : E3, (a : E3 → ℝ) x = 0 → (b : E3 → ℝ) x = 1
  a_out : ∀ x : E3, r₂ < ‖x - z‖ → (a : E3 → ℝ) x = 1
  cl_big : ∀ j ≤ A.J, ∀ y : E3, ‖y - z‖ ≤ r₂ + 10 * (A.L : ℝ) ^ (A.J + 1) → CD.cof A.L j y ∈ A.Cl
  et_sum : ∀ x : E3, ‖x - z‖ ≤ r₂ → ∑ Q ∈ T.Cs, (et Q : E3 → ℝ) x = 1
  et_supp : ∀ Q (x : E3), (et Q : E3 → ℝ) x ≠ 0 → ∀ k, |x k - ctr A.L Q k| ≤ (A.L : ℝ) ^ A.J

namespace Cpt

variable {A : Alg} {T : A.Sta} (X : Cpt A T)

open Classical in
section

/-- 块的中心处的值。 -/
noncomputable def ac (c : Blk) : ℝ := (X.a : E3 → ℝ) (ct A.L c)
noncomputable def bc (c : Blk) : ℝ := (X.b : E3 → ℝ) (ct A.L c)

/-- 胞腔的源 `(a_c - a) I_c ξ_c`。 -/
noncomputable def Fc (c : Blk) (ξ : Xc) : Sm := ml (X.ac c • one1 - X.a) (X.D.Ic A.L c ξ)

/-- 最粗的场的源 `(1 - a) η_Q B`。 -/
noncomputable def FQ (Q : Blk) : Sm := ml (one1 - X.a) (ml (X.et Q) X.B)

/-- 深度。 -/
def mc (c : A.C) (y : Yc) : ℕ := min (A.p c.1 y) (c.1.lev - 1)
def mQ (T : A.Sta) (Q : Blk) : ℕ := min (T.pQ Q) A.J

/-- 补偿的噪声，来自胞腔 `c`。 -/
noncomputable def g1 (d c : A.C) (y : Yc) : CD.HW :=
  if d.1.lev < c.1.lev ∧ c.1.lev ≤ d.1.lev + mc c y then
    X.D.vec A.odd.pos d.1 (X.D.it A.L c.1.lev (c.1.lev - (d.1.lev + 1)) (X.Fc c.1 y.1)) else 0

/-- 补偿的噪声，来自 `L^J`-块 `Q`。 -/
noncomputable def g2 (d : A.C) (Q : Blk) : CD.HW :=
  if d.1.lev < A.J + 1 ∧ A.J + 1 ≤ d.1.lev + mQ T Q then
    X.D.vec A.odd.pos d.1 (X.D.it A.L (A.J + 1) (A.J + 1 - (d.1.lev + 1)) (X.FQ Q)) else 0

/-- 全部补偿。 -/
noncomputable def gv (E : Finset A.C) (σ : A.C → Yc) (d : A.C) : CD.HW :=
  -(∑ c ∈ E, X.g1 d c (σ c) + ∑ Q ∈ T.Cs, X.g2 d Q)

/-! ### 几何 -/

lemma Lpos : (0 : ℝ) < A.L := by exact_mod_cast A.odd.pos
lemma L180 : (180 : ℝ) ≤ A.L := by exact_mod_cast A.large

lemma Bc_iff {c : Blk} {x : E3} : x ∈ CD.Bc A.L c ↔ ∀ k, |x k - ctr A.L c k| ≤ CD.Rc A.L c.lev := by
  simp only [CD.Bc, Set.mem_pi, mem_univ, true_implies, Set.mem_Icc]
  exact forall_congr' fun k => by rw [abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma Rc2 (i : ℕ) : 2 * CD.Rc A.L i ≤ (A.L : ℝ) ^ (i + 1) := by
  rw [pow_succ, mul_comm (_ ^ _)]; exact CD.Rc_le (by have := A.large; omega) i

/-- `F_c ≠ 0` 时 `c` 靠近过渡区。 -/
lemma Fc_near {c : Blk} {ξ : Xc} {y : E3} (h : (X.Fc c ξ : E3 → ℝ) y ≠ 0) : y ∈ CD.Bc A.L c ∧ ‖y - X.z‖ ≤ X.r₂ + (A.L : ℝ) ^ (c.lev + 1) := by
  have h1 : y ∈ CD.Bc A.L c := by
    by_contra h2
    refine h ?_
    show _ * (X.D.Ic A.L c ξ : E3 → ℝ) y = 0
    rw [X.D.Ic_supp A.odd.pos c ξ h2, mul_zero]
  refine ⟨h1, ?_⟩
  by_contra h2
  push Not at h2
  -- 整个 `Bc` 在区域之外
  have hR0 := CD.Rc_pos (L := A.L) c.lev
  have h3 : ∀ w ∈ CD.Bc A.L c, (X.a : E3 → ℝ) w = 1 := fun w hw => by
    refine X.a_out w ?_
    have h4 : ‖y - w‖ ≤ (A.L : ℝ) ^ (c.lev + 1) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      have a1 := Bc_iff.1 h1 k; have a2 := Bc_iff.1 hw k
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have a3 := abs_sub_le (y k) (ctr A.L c k) (w k)
      rw [abs_sub_comm (ctr A.L c k : ℝ) (w k)] at a3
      linarith [Rc2 (A := A) c.lev]
    have h5 := norm_sub_le_norm_sub_add_norm_sub y w X.z
    linarith
  refine h ?_
  show (X.ac c * 1 - (X.a : E3 → ℝ) y) * _ = 0
  have h4 : (ct A.L c : E3) ∈ CD.Bc A.L c := Bc_iff.2 fun k => by simp only [ct, sub_self, abs_zero]; exact hR0.le
  rw [ac, h3 _ h4, h3 _ h1]; simp

lemma FQ_near {Q : Blk} {y : E3} (h : (X.FQ Q : E3 → ℝ) y ≠ 0) : (∀ k, |y k - ctr A.L Q k| ≤ (A.L : ℝ) ^ A.J) ∧ ‖y - X.z‖ ≤ X.r₂ := by
  constructor
  · refine X.et_supp Q y fun h1 => h ?_
    show _ * ((X.et Q : E3 → ℝ) y * _) = 0
    rw [h1, zero_mul, mul_zero]
  · by_contra h2; push Not at h2
    refine h ?_
    show (1 - (X.a : E3 → ℝ) y) * _ = 0
    rw [X.a_out y h2, sub_self, zero_mul]

/-- 含 `y` 的胞腔的父块离 `y` 不远。 -/
lemma par_cof (j : ℕ) (y : E3) (k : Fin 3) : |y k - ctr A.L ⟨j + 1, par A.L (CD.cof A.L j y).pos⟩ k| ≤ (A.L : ℝ) ^ (j + 1) / 2 := by
  have h1 := CD.Qh_dist (CD.cof_mem (L := A.L) A.odd.pos j y) k
  set c := CD.cof A.L j y with hc
  have hcl : c.lev = j := rfl
  have h2 := par_bound A.odd (c.pos k)
  have h3 : (2 : ℝ) * |(c.pos k : ℝ) - A.L * (par A.L c.pos k : ℝ)| ≤ A.L - 1 := by
    have : ((2 * |c.pos k - A.L * ((c.pos k + (A.L : ℤ) / 2) / A.L)| : ℤ) : ℝ) ≤ ((A.L - 1 : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    simpa [par] using this
  have hu : (0 : ℝ) < (A.L : ℝ) ^ j := by have := Lpos (A := A); positivity
  have h4 : (ctr A.L c k : ℝ) - ctr A.L ⟨j + 1, par A.L c.pos⟩ k = (A.L : ℝ) ^ j * ((c.pos k : ℝ) - A.L * (par A.L c.pos k : ℝ)) := by
    simp only [ctr, hcl]; push_cast; rw [pow_succ]; ring
  have h5 := abs_sub_le (y k) (ctr A.L c k) (ctr A.L ⟨j + 1, par A.L c.pos⟩ k)
  rw [h4, abs_mul, abs_of_pos hu] at h5
  rw [hcl] at h1
  rw [pow_succ]
  nlinarith

variable {S : Strat A.C} (hS : S.nxt = A.nxt) {σ : A.C → Yc}

/-- `f_q` 不为零处附近有 `F` 不为零处。 -/
lemma it_near {i q : ℕ} (hq : q < i) {f : Sm} {y : E3} (h : (X.D.it A.L i q f : E3 → ℝ) y ≠ 0) :
    ∃ w, (f : E3 → ℝ) w ≠ 0 ∧ ‖w - y‖ ≤ (A.L : ℝ) ^ i := by
  by_contra h1
  push Not at h1
  refine h (X.D.it_supp (by have := A.large; omega) i f q hq y fun z hz => ?_)
  by_contra h2
  have h3 := h1 z h2
  have := Lpos (A := A)
  have : (0 : ℝ) < (A.L : ℝ) ^ (i - q) := by positivity
  linarith

lemma pow_up {i j : ℕ} (h : i ≤ j) : (A.L : ℝ) ^ i ≤ (A.L : ℝ) ^ j := pow_le_pow_right₀ (by have := L180 (A := A); linarith) h

/-- 转成整数的不等式。 -/
lemma NN_of {c x : Blk} {y : E3} {e : ℝ} (h1 : ∀ k, |y k - ctr A.L c k| ≤ e) (h2 : ∀ k, |y k - ctr A.L x k| ≤ (side A.L x : ℝ) / 2)
    (h3 : 2 * e ≤ (4 * A.L + 1) * (A.L : ℝ) ^ c.lev) : A.NN c x := fun k => by
  have a1 := h1 k; have a2 := h2 k
  have a3 := abs_sub_le (ctr A.L c k : ℝ) (y k) (ctr A.L x k)
  rw [abs_sub_comm (ctr A.L c k : ℝ) (y k)] at a3
  have a4 : (2 : ℝ) * |(ctr A.L c k : ℝ) - ctr A.L x k| ≤ (4 * A.L + 1) * (side A.L c : ℝ) + side A.L x := by
    have : (side A.L c : ℝ) = (A.L : ℝ) ^ c.lev := by simp [side]
    rw [this]; linarith
  exact_mod_cast a4

/-- 补偿 `c` 用到的胞腔在 `Cl` 中。 -/
lemma src_cl {c : A.C} {ξ : Xc} {q j : ℕ} (hq : j + (q + 1) = c.1.lev) {y : E3}
    (h : (X.D.it A.L c.1.lev q (X.Fc c.1 ξ) : E3 → ℝ) y ≠ 0) : CD.cof A.L j y ∈ A.Cl := by
  obtain ⟨w, h1, h2⟩ := X.it_near (by omega) h
  have hc := A.Cl_lev _ c.2
  refine X.cl_big j (by omega) y ?_
  have h3 := (X.Fc_near h1).2
  have h4 := norm_sub_le_norm_sub_add_norm_sub y w X.z
  rw [norm_sub_rev y w] at h4
  have h5 := pow_up (A := A) (show c.1.lev + 1 ≤ A.J + 1 by omega)
  have h6 := pow_up (A := A) (show c.1.lev ≤ A.J + 1 by omega)
  have : (0 : ℝ) < (A.L : ℝ) ^ (A.J + 1) := by have := Lpos (A := A); positivity
  linarith

include hS in
/-- **补偿 `c` 用到的胞腔最终都会揭示。** -/
lemma src_rev {c : A.C} (hc : c ∈ Ef S σ) {q j : ℕ} (hq : j + (q + 1) = c.1.lev) (hp : q + 1 ≤ A.p c.1 (σ c)) {y : E3} {ξ : Xc}
    (h : (X.D.it A.L c.1.lev q (X.Fc c.1 ξ) : E3 → ℝ) y ≠ 0) (hcl : CD.cof A.L j y ∈ A.Cl) : (⟨CD.cof A.L j y, hcl⟩ : A.C) ∈ Ef S σ := by
  obtain ⟨w, h1, h2⟩ := X.it_near (by omega) h
  refine stop_all hS ⟨(CD.cof A.L j y).pos, fun k => by simp; positivity, fun hΩ => ?_⟩
  refine not_bad A.odd.pos (Nat.le_add_left 1 _) hΩ (Or.inr (Or.inl ⟨c, hc, by omega, ?_, ?_⟩))
  · show max 1 (c.1.lev + 1 - A.p c.1 (σ c)) ≤ j + 1
    omega
  · have h3 := (X.Fc_near h1).1
    refine NN_of (y := y) (e := CD.Rc A.L c.1.lev + (A.L : ℝ) ^ c.1.lev) (fun k => ?_) (fun k => ?_) ?_
    · have h4 := Bc_iff.1 h3 k
      have h5 := (norm_le_pi_norm (w - y) k).trans h2
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h5
      exact (abs_sub_le _ (w k) _).trans (by linarith)
    · refine (par_cof j y k).trans (le_of_eq ?_)
      simp only [side]; push_cast; rfl
    · have h6 := Rc2 (A := A) c.1.lev
      rw [pow_succ] at h6
      have : (0 : ℝ) < (A.L : ℝ) ^ c.1.lev := by have := Lpos (A := A); positivity
      have := L180 (A := A)
      nlinarith

include hS in
/-- **补偿 `c` 用到的胞腔都在 `c` 之后揭示。** -/
lemma src_pre {c d : A.C} (hc : c ∈ Ef S σ) (hd : d ∈ Ef S σ) {ξ : Xc} {q : ℕ} (hq : d.1.lev + (q + 1) = c.1.lev) {y : E3}
    (h : (X.D.it A.L c.1.lev q (X.Fc c.1 ξ) : E3 → ℝ) y ≠ 0) (hy : y ∈ CD.Qh A.L d.1) : c ∈ pre S σ d := by
  have hne : c ≠ d := fun h1 => by subst h1; omega
  refine (preA_total hne _ ∅ (Finset.notMem_empty _) (Finset.notMem_empty _) hc hd).resolve_right fun h1 => ?_
  obtain ⟨k, hk⟩ := lemma_15_3_a hS hc h1 (by omega)
  obtain ⟨w, h2, h3⟩ := X.it_near (by omega) h
  have h4 := Bc_iff.1 (X.Fc_near h2).1 k
  have h5 := (norm_le_pi_norm (w - y) k).trans h3
  rw [Pi.sub_apply, Real.norm_eq_abs] at h5
  have h6 := CD.Qh_dist hy k
  have h7 : (7 : ℝ) * (A.L : ℝ) ^ (c.1.lev + 1) < |(ctr A.L d.1 k : ℝ) - ctr A.L c.1 k| := by exact_mod_cast hk
  have h8 := abs_sub_le (ctr A.L d.1 k : ℝ) (y k) (ctr A.L c.1 k)
  have h9 := abs_sub_le (y k) (w k) (ctr A.L c.1 k)
  rw [abs_sub_comm (ctr A.L d.1 k : ℝ) (y k)] at h8
  rw [abs_sub_comm (y k) (w k)] at h9
  have h10 := Rc2 (A := A) c.1.lev
  have h11 := pow_up (A := A) (show c.1.lev ≤ c.1.lev + 1 by omega)
  have h12 := pow_up (A := A) (show d.1.lev ≤ c.1.lev + 1 by omega)
  have : (0 : ℝ) < (A.L : ℝ) ^ (c.1.lev + 1) := by have := Lpos (A := A); positivity
  linarith

/-- 补偿 `Q` 用到的胞腔在 `Cl` 中。 -/
lemma srcQ_cl {Q : Blk} {q j : ℕ} (hq : j + (q + 1) = A.J + 1) {y : E3}
    (h : (X.D.it A.L (A.J + 1) q (X.FQ Q) : E3 → ℝ) y ≠ 0) : CD.cof A.L j y ∈ A.Cl := by
  obtain ⟨w, h1, h2⟩ := X.it_near (by omega) h
  refine X.cl_big j (by omega) y ?_
  have h3 := (X.FQ_near h1).2
  have h4 := norm_sub_le_norm_sub_add_norm_sub y w X.z
  rw [norm_sub_rev y w] at h4
  have : (0 : ℝ) < (A.L : ℝ) ^ (A.J + 1) := by have := Lpos (A := A); positivity
  linarith

include hS in
/-- **补偿 `Q` 用到的胞腔最终都会揭示。** -/
lemma srcQ_rev {Q : Blk} (hQ : Q ∈ T.Cs) {q j : ℕ} (hq : j + (q + 1) = A.J + 1) (hp : q + 1 ≤ T.pQ Q) {y : E3}
    (h : (X.D.it A.L (A.J + 1) q (X.FQ Q) : E3 → ℝ) y ≠ 0) (hcl : CD.cof A.L j y ∈ A.Cl) : (⟨CD.cof A.L j y, hcl⟩ : A.C) ∈ Ef S σ := by
  obtain ⟨w, h1, h2⟩ := X.it_near (by omega) h
  refine stop_all hS ⟨(CD.cof A.L j y).pos, fun k => by simp; positivity, fun hΩ => ?_⟩
  have hjJ : j + 1 ≤ A.J := Om_le (J := A.J) A.odd.pos (Nat.le_add_left 1 _) hΩ
  refine not_bad A.odd.pos (Nat.le_add_left 1 _) hΩ (Or.inl ((T.sb_iff _ _).2 (Or.inl ⟨Q, hQ, by omega, ?_, ?_⟩)))
  · show max 1 (A.J + 1 - T.pQ Q) ≤ j + 1
    omega
  · have h3 := (X.FQ_near h1).1
    refine NN_of (y := y) (e := (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)) (fun k => ?_) (fun k => ?_) ?_
    · have h4 := h3 k
      have h5 := (norm_le_pi_norm (w - y) k).trans h2
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h5
      exact (abs_sub_le _ (w k) _).trans (by linarith)
    · refine (par_cof j y k).trans (le_of_eq ?_)
      simp only [side]; push_cast; rfl
    · rw [T.Cs_lev Q hQ, pow_succ]
      have : (0 : ℝ) < (A.L : ℝ) ^ A.J := by have := Lpos (A := A); positivity
      have := L180 (A := A)
      nlinarith

end

end Cpt

end FC

end Flow

end ConformalPhi4
