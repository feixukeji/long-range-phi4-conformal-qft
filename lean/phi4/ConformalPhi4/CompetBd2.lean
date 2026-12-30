/-
引理 15.9(b)，第二部分：层 `k ≥ 1` 的终块上，余项、备用噪声的场与原来的场的界。

以 `u = L^k`、`e = Δ + |l|` 计，在 `Q` 的闭方体上
* `Er_big`：`|∂^l Er| ≤ C ϱ u^{-e}`；
* `PhiG_big`：`|∂^l Φ^G| ≤ C ϱ u^{-e}`；
* `Phi_big`：`|∂^l Φ| ≤ C ϱ u^{-e}`，`|l| ≥ 1`。
-/
import ConformalPhi4.CompetBd

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD

lemma L_small {L : ℕ} (hL : 180 ≤ L) : (L : ℝ) ^ (-(1 / 30) : ℝ) ≤ 7 / 8 := by
  have hL' : (180 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : ((8 / 7 : ℝ) ^ 30) ^ (-(1 / 30) : ℝ) = 7 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((30 : ℕ) : ℝ) * (-(1 / 30)) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  rw [← h1]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_trans (by norm_num) hL') (by norm_num)

/-- 一层的贡献换到第 `k` 层的单位。 -/
lemma geo {L : ℕ} (hL : 180 ≤ L) {k i : ℕ} (h : k ≤ i + 1) {e s : ℝ} (hs : 0 ≤ s) (he : s + 1 / 30 ≤ e) :
    ((L : ℝ) ^ i) ^ (-e) * (L : ℝ) ^ (s * ((i - k : ℕ) : ℝ)) ≤ ((L : ℝ) ^ k) ^ (-e) * (L : ℝ) ^ e * (7 / 8) ^ (i + 1 - k) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨q, hq⟩ : ∃ q, i + 1 = k + q := ⟨i + 1 - k, by omega⟩
  have hq' : i + 1 - k = q := by omega
  have h1 : (L : ℝ) ^ (-(1 / 30) * (q : ℝ)) ≤ (7 / 8) ^ q := by
    rw [Real.rpow_mul hL0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (L_small hL) q
  rw [hq']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [← Real.rpow_natCast (L : ℝ) i, ← Real.rpow_natCast (L : ℝ) k, ← Real.rpow_mul hL0.le, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0,
    ← Real.rpow_add hL0, ← Real.rpow_add hL0]
  refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
  have h2 : ((i - k : ℕ) : ℝ) ≤ q := by exact_mod_cast (by omega : i - k ≤ q)
  have h3 : (i : ℝ) + 1 = k + q := by exact_mod_cast hq
  have h4 := mul_le_mul_of_nonneg_left h2 hs
  have h5 : (0 : ℝ) ≤ q := by positivity
  have h6 := mul_le_mul_of_nonneg_right he h5
  have h7 : (i : ℝ) = k + q - 1 := by linarith
  rw [h7]; nlinarith

lemma geo_sum (k J : ℕ) : ∑ i ∈ Finset.range (J + 1), (if k ≤ i + 1 then (7 / 8 : ℝ) ^ (i + 1 - k) else 0) ≤ 8 := by
  rw [← Finset.sum_filter]
  have h1 : ∑ i ∈ (Finset.range (J + 1)).filter (fun i => k ≤ i + 1), (7 / 8 : ℝ) ^ (i + 1 - k) =
      ∑ q ∈ ((Finset.range (J + 1)).filter (fun i => k ≤ i + 1)).image (fun i => i + 1 - k), (7 / 8 : ℝ) ^ q := by
    refine (Finset.sum_image fun a ha b hb h => ?_).symm
    have h2 := (Finset.mem_filter.1 ha).2; have h3 := (Finset.mem_filter.1 hb).2
    omega
  rw [h1]
  have h2 : HasSum (fun q : ℕ => (7 / 8 : ℝ) ^ q) 8 := by
    have := hasSum_geometric_of_lt_one (r := (7 / 8 : ℝ)) (by norm_num) (by norm_num)
    rwa [show (1 - 7 / 8 : ℝ)⁻¹ = 8 by norm_num] at this
  exact sum_le_hasSum _ (fun _ _ => by positivity) h2

namespace Cpt

variable {A : Alg} {T : A.Sta} {X : Cpt A T}

open Classical in
section

variable {N : ℕ} {w ϱ Ce : ℝ} {bQ : Blk → ℝ} (O : X.Ok N w ϱ Ce bQ)
variable {S : Strat A.C} (hS : S.nxt = A.nxt) {σ : A.C → Yc} {Q : Blk} (hQ : Fin' (Ωf S σ) A.L Q) (hk : 1 ≤ Q.lev)

include hS hQ hk O in
/-- 碰到终块的已揭示胞腔。 -/
lemma Ok.src_reg {c : A.C} (hc : c ∈ Ef S σ) {x : E3} (h : x ∈ Sq A.L c.1) (hx : x ∈ Cq A.L Q) :
    Q.lev ≤ c.1.lev + 1 ∧ A.p c.1 (σ c) ≤ c.1.lev - Q.lev ∧ mc c (σ c) = A.p c.1 (σ c) := by
  have h1 := O.Sq_infl h hx
  have h2 := infl_far hS hQ.1 hc h1
  have h3 := infl_reg hQ.1 hk hc h1 h2
  unfold mc
  rcases le_or_gt Q.lev c.1.lev with h4 | h4
  · rw [max_eq_left h4] at h3; omega
  · rw [max_eq_right h4.le] at h3; omega

include O in
/-- `K^m L^{-2m} L^{5m/3} ≤ 1`。 -/
lemma Ok.res_num (m : ℕ) : X.D.Kρ ^ m * ((A.L : ℝ) ^ m)⁻¹ ^ 2 * (A.L : ℝ) ^ (5 / 3 * (m : ℝ)) ≤ 1 := by
  have hL := Lpos (A := A)
  have hL1 : (1 : ℝ) ≤ A.L := by have := L180 (A := A); linarith
  have hK := X.D.Kρ_ge
  have h1 : X.D.Kρ * ((A.L : ℝ)⁻¹ ^ 2) * (A.L : ℝ) ^ (5 / 3 : ℝ) ≤ 1 := by
    have h2 := O.K_le
    have h3 : (A.L : ℝ)⁻¹ ^ 2 = (A.L : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_neg hL.le, inv_pow]; norm_num
    rw [h3]
    calc _ ≤ (A.L : ℝ) ^ (1 / 5 : ℝ) / 2 * (A.L : ℝ) ^ (-2 : ℝ) * (A.L : ℝ) ^ (5 / 3 : ℝ) := by gcongr
      _ = (A.L : ℝ) ^ (1 / 5 + -2 + 5 / 3 : ℝ) / 2 := by rw [Real.rpow_add hL, Real.rpow_add hL]; ring
      _ ≤ 1 / 2 := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
      _ ≤ 1 := by norm_num
  calc _ = (X.D.Kρ * ((A.L : ℝ)⁻¹ ^ 2) * (A.L : ℝ) ^ (5 / 3 : ℝ)) ^ m := by
        rw [mul_pow, mul_pow, Real.rpow_mul hL.le, Real.rpow_natCast, inv_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by positivity) h1

lemma lam_pow {u s : ℝ} (hu : 0 < u) (hs : 1 ≤ s) {n N : ℕ} (h : n ≤ N) (Δ : ℝ) : u ^ (-Δ) * (s * u⁻¹) ^ n ≤ s ^ N * u ^ (-(Δ + n)) := by
  have h1 : u ^ (-(Δ + n)) = u ^ (-Δ) * u⁻¹ ^ n := by rw [neg_add, Real.rpow_add hu, Real.rpow_neg hu.le (n : ℝ), Real.rpow_natCast, inv_pow]
  rw [h1, mul_pow]
  have := pow_le_pow_right₀ hs h
  calc _ = s ^ n * (u ^ (-Δ) * u⁻¹ ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

include O in
lemma Ok.w_ratio (c : A.C) : (A.L : ℝ) ^ (c.1.lev + 1) / w ≤ 1 :=
  (div_le_one O.w0).2 ((pow_up (by have := A.Cl_lev _ c.2; omega)).trans O.w1)

include O in
/-- 逐层求和，用 `geo`。 -/
lemma Ok.sum_core (E : Finset A.C) (f : A.C → ℝ) {x : E3} {k : ℕ} (hlev : ∀ c ∈ E, x ∈ Sq A.L c.1 → k ≤ c.1.lev + 1) {H e s : ℝ} (hH : 0 ≤ H) (hs : 0 ≤ s) (he : s + 1 / 30 ≤ e)
    (h0 : ∀ c ∈ E, x ∉ Sq A.L c.1 → f c = 0)
    (h1 : ∀ c ∈ E, x ∈ Sq A.L c.1 → |f c| ≤ H * ((uu A.L c.1) ^ (-e) * (A.L : ℝ) ^ (s * ((c.1.lev - k : ℕ) : ℝ)))) :
    |∑ c ∈ E, f c| ≤ 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ e * H * ((A.L : ℝ) ^ k) ^ (-e) := by
  have hL := Lpos (A := A)
  set Z := ((A.L : ℝ) ^ k) ^ (-e) * (A.L : ℝ) ^ e with hZ
  have hZ0 : 0 ≤ Z := by positivity
  refine (O.sum_lev E x f (fun i => H * Z * if k ≤ i + 1 then (7 / 8 : ℝ) ^ (i + 1 - k) else 0) (fun i => by positivity) h0
    fun c hc h => ?_).trans ?_
  · have h2 := hlev c hc h
    refine (h1 c hc h).trans ?_
    rw [if_pos h2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (geo A.large h2 hs he) hH
  · rw [← Finset.mul_sum]
    calc _ ≤ (A.L : ℝ) ^ 3 * (H * Z * 8) := by gcongr; exact geo_sum _ _
      _ = _ := by rw [hZ]; ring

include hS hQ hk O in
lemma Ok.sum_big (f : A.C → ℝ) {x : E3} (hx : x ∈ Cq A.L Q) {H e s : ℝ} (hH : 0 ≤ H) (hs : 0 ≤ s) (he : s + 1 / 30 ≤ e)
    (h0 : ∀ c ∈ Ef S σ, x ∉ Sq A.L c.1 → f c = 0)
    (h1 : ∀ c ∈ Ef S σ, x ∈ Sq A.L c.1 → |f c| ≤ H * ((uu A.L c.1) ^ (-e) * (A.L : ℝ) ^ (s * ((c.1.lev - Q.lev : ℕ) : ℝ)))) :
    |∑ c ∈ Ef S σ, f c| ≤ 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ e * H * ((A.L : ℝ) ^ Q.lev) ^ (-e) :=
  O.sum_core (Ef S σ) f (fun c hc h => (O.src_reg hS hQ hk hc h hx).1) hH hs he h0 h1

lemma pw_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Sm) (l : List (Fin 3)) (x : E3) :
    (pw l (∑ i ∈ s, f i) : E3 → ℝ) x = ∑ i ∈ s, (pw l (f i) : E3 → ℝ) x := by rw [map_sum, sm_sum_apply]

/-- 支集外各阶导数为零。 -/
lemma pw_supp {c : Blk} {f : Sm} (h : ∀ x ∉ Sq A.L c, (f : E3 → ℝ) x = 0) (l : List (Fin 3)) {x : E3} (hx : x ∉ Sq A.L c) : (pw l f : E3 → ℝ) x = 0 :=
  pw_loc (Sq_closed A.L c).isOpen_compl (fun y hy => h y hy) l x hx

lemma Le_le {e : ℝ} {n : ℕ} (h : e ≤ n) : (A.L : ℝ) ^ e ≤ (A.L : ℝ) ^ n := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by have := L180 (A := A); linarith) h

lemma Δ_len {l : List (Fin 3)} {N : ℕ} (hl : l.length ≤ N) : X.D.Δ + l.length ≤ ((N + 2 : ℕ) : ℝ) := by
  have := X.D.hΔ'; have : (l.length : ℝ) ≤ N := by exact_mod_cast hl
  push_cast; linarith

/-- 备用噪声的场。 -/
noncomputable def CG (L N : ℕ) : ℝ := 8 * (L : ℝ) ^ 3 * (L : ℝ) ^ (N + 2)

lemma CG_pos : 0 < CG A.L N := by unfold CG; have := Lpos (A := A); positivity

include hS hQ hk O in
theorem Ok.PhiG_big {l : List (Fin 3)} (hl : l.length ≤ N) {x : E3} (hx : x ∈ Cq A.L Q) :
    |(pw l (X.PhiG S σ) : E3 → ℝ) x| ≤ CG A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + l.length)) := by
  have hL := Lpos (A := A)
  have hϱ := O.ϱ1
  have hΔ := O.Δ1
  rw [PhiG, pw_sum_apply]
  refine (O.sum_big hS hQ hk _ hx (H := ϱ) (e := X.D.Δ + l.length) (s := 1 / 2) (by linarith) (by norm_num)
    (by have : (0 : ℝ) ≤ l.length := by positivity
        linarith)
    (fun c _ h => pw_supp (fun y hy => X.D.Ic_supp A.odd.pos c.1 _ fun h => hy (Bc_Sq _ h)) l h) fun c hc h => ?_).trans ?_
  · obtain ⟨h1, h2, _⟩ := O.src_reg hS hQ hk hc h hx
    have hu : (0 : ℝ) < uu A.L c.1 := by positivity
    refine (X.D.om_bd A.odd.pos (N + 2) c.1 (σ c).2 l (by omega) x (mem_univ _)).trans ?_
    have h3 := lam_pow hu le_rfl (le_refl l.length) X.D.Δ
    rw [one_mul, one_pow, one_mul] at h3
    have h4 : X.D.om A.L (N + 2) c.1 (σ c).2 ≤ ϱ * (A.L : ℝ) ^ (1 / 2 * ((c.1.lev - Q.lev : ℕ) : ℝ)) := by
      refine (O.om2 c.1 c.2 (σ c)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      refine Real.rpow_le_rpow_of_exponent_le (by have := L180 (A := A); linarith) ?_
      have : (A.p c.1 (σ c) : ℝ) ≤ ((c.1.lev - Q.lev : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have h5 := X.D.om_nonneg (L := A.L) (N + 2) c.1 (σ c).2
    calc _ = (uu A.L c.1 ^ (-X.D.Δ) * (uu A.L c.1)⁻¹ ^ l.length) * X.D.om A.L (N + 2) c.1 (σ c).2 := by ring
      _ ≤ uu A.L c.1 ^ (-(X.D.Δ + l.length)) * (ϱ * (A.L : ℝ) ^ (1 / 2 * ((c.1.lev - Q.lev : ℕ) : ℝ))) := mul_le_mul h3 h4 h5 (by positivity)
      _ = _ := by ring
  · unfold CG
    have := Le_le (A := A) (Δ_len (X := X) hl)
    gcongr

/-- 余项的常数。 -/
noncomputable def CR (n1 Ce : ℝ) (L N : ℕ) : ℝ := CG L N * (3 * 2 ^ N) + CG L N * (108 * n1 * 2 ^ N) + (3 * (L : ℝ)) ^ 3 * (288 * n1 * Ce * (L : ℝ) ^ 2 * 4 ^ N)

include O in
/-- 已知 `ω^G ≤ ϱ L^{p/2}` 时换位误差的界。 -/
lemma Ok.Gc_le {l : List (Fin 3)} (hl : l.length ≤ N) (c : A.C) (η : Xc) (x : E3) :
    |(pw l (X.Gc c.1 η) : E3 → ℝ) x| ≤ 3 * 2 ^ N * (uu A.L c.1 ^ (-(X.D.Δ + l.length)) * X.D.om A.L (N + 2) c.1 η) := by
  have hL := Lpos (A := A)
  have hu : (0 : ℝ) < uu A.L c.1 := by positivity
  have hw := O.w0
  have h5 := X.D.om_nonneg (L := A.L) (N + 2) c.1 η
  refine (O.src O.b_bd c.2 η l (by omega) x (mem_univ _)).trans ?_
  have h3 := lam_pow hu one_le_two hl X.D.Δ
  have h4 := O.w_ratio c
  calc _ = 3 * ((A.L : ℝ) ^ (c.1.lev + 1) / w) * (uu A.L c.1 ^ (-X.D.Δ) * (2 * (uu A.L c.1)⁻¹) ^ l.length) * X.D.om A.L (N + 2) c.1 η := by ring
    _ ≤ 3 * 1 * (2 ^ N * uu A.L c.1 ^ (-(X.D.Δ + l.length))) * X.D.om A.L (N + 2) c.1 η := by gcongr
    _ = _ := by ring

include O in
/-- 余项的界，`m_c` 任意。 -/
lemma Ok.Rc_le {l : List (Fin 3)} (hl : l.length ≤ N) (c : A.C) (y : Yc) (x : E3) :
    |(pw l (X.D.it A.L c.1.lev (mc c y) (X.Fc c.1 y.1)) : E3 → ℝ) x| ≤ 108 * n1 X.D.ρ * 2 ^ N * ((A.L : ℝ) ^ (c.1.lev + 1) / w) *
      (uu A.L c.1 ^ (-(X.D.Δ + l.length)) * (X.D.Kρ ^ mc c y * ((A.L : ℝ) ^ mc c y)⁻¹ ^ 2) * X.D.om A.L (N + 2) c.1 y.1) := by
  have hL := Lpos (A := A)
  have hu : (0 : ℝ) < uu A.L c.1 := by positivity
  have hw := O.w0
  have hn := X.D.n1ρ_ge
  have hK := X.D.Kρ_ge
  have h5 := X.D.om_nonneg (L := A.L) (N + 2) c.1 y.1
  refine (O.Rc_bdd y l hl x (mem_univ _)).trans ?_
  have h3 := lam_pow hu one_le_two hl X.D.Δ
  calc _ = 108 * n1 X.D.ρ * ((A.L : ℝ) ^ (c.1.lev + 1) / w) * (uu A.L c.1 ^ (-X.D.Δ) * (2 * (uu A.L c.1)⁻¹) ^ l.length) *
        ((X.D.Kρ ^ mc c y * ((A.L : ℝ) ^ mc c y)⁻¹ ^ 2) * X.D.om A.L (N + 2) c.1 y.1) := by ring
    _ ≤ 108 * n1 X.D.ρ * ((A.L : ℝ) ^ (c.1.lev + 1) / w) * (2 ^ N * uu A.L c.1 ^ (-(X.D.Δ + l.length))) *
        ((X.D.Kρ ^ mc c y * ((A.L : ℝ) ^ mc c y)⁻¹ ^ 2) * X.D.om A.L (N + 2) c.1 y.1) := by gcongr
    _ = _ := by ring

include O in
/-- 最粗的场的余项的界。 -/
lemma Ok.RQ_le {l : List (Fin 3)} (hl : l.length ≤ N) {P : Blk} (hP : P ∈ T.Cs) (x : E3) :
    |(pw l (X.D.it A.L (A.J + 1) (mQ T P) (X.FQ P)) : E3 → ℝ) x| ≤ 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N *
      (((A.L : ℝ) ^ A.J) ^ (-(X.D.Δ + l.length)) * (X.D.Kρ ^ mQ T P * ((A.L : ℝ) ^ mQ T P)⁻¹ ^ 2) * bQ P) := by
  have hL := Lpos (A := A)
  have ht : (0 : ℝ) < (A.L : ℝ) ^ A.J := by positivity
  have hn := X.D.n1ρ_ge
  have hK := X.D.Kρ_ge
  have hC := O.Ce1
  have h5 := O.bQ0 P
  refine (O.RQ_bdd hP l hl x (mem_univ _)).trans ?_
  have h3 := lam_pow ht (by norm_num : (1 : ℝ) ≤ 4) hl X.D.Δ
  have e : 2 * ((A.L : ℝ) ^ (A.J + 1))⁻¹ * (2 * A.L) = 4 * ((A.L : ℝ) ^ A.J)⁻¹ := by rw [pow_succ]; field_simp; ring
  rw [e]
  calc _ = 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * (((A.L : ℝ) ^ A.J) ^ (-X.D.Δ) * (4 * ((A.L : ℝ) ^ A.J)⁻¹) ^ l.length) *
        ((X.D.Kρ ^ mQ T P * ((A.L : ℝ) ^ mQ T P)⁻¹ ^ 2) * bQ P) := by ring
    _ ≤ 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * (4 ^ N * ((A.L : ℝ) ^ A.J) ^ (-(X.D.Δ + l.length))) *
        ((X.D.Kρ ^ mQ T P * ((A.L : ℝ) ^ mQ T P)⁻¹ ^ 2) * bQ P) := by gcongr
    _ = _ := by ring

/-- 碰到一点的 `L^J`-块至多 `(3L)³` 个。 -/
lemma cnt_Cs (x : E3) : (((T.Cs.filter fun P => ∀ k, |x k - ctr A.L P k| ≤ (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)).card : ℕ) : ℝ) ≤ (3 * (A.L : ℝ)) ^ 3 := by
  have hL := L180 (A := A)
  have hq : (0 : ℝ) < (A.L : ℝ) ^ A.J := by positivity
  set F := T.Cs.filter fun P => ∀ k, |x k - ctr A.L P k| ≤ (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1) with hF
  have h1 : F.card = (F.image fun P => P.pos).card := by
    refine (Finset.card_image_of_injOn fun c hc d hd h => ?_).symm
    exact Blk.ext ((T.Cs_lev _ (Finset.mem_filter.1 hc).1).trans (T.Cs_lev _ (Finset.mem_filter.1 hd).1).symm) h
  rw [h1]
  have h2 := card_pos (y := x) hq (by positivity : (0 : ℝ) ≤ (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)) (F.image fun P => P.pos) fun a ha k => by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hP
    have h5 := h4 k
    rw [abs_sub_comm] at h5
    simpa [ctr, T.Cs_lev _ h3] using h5
  refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
  have e : 2 * ((A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)) / (A.L : ℝ) ^ A.J = 2 * (1 + A.L) := by rw [pow_succ]; field_simp
  rw [e]; linarith

include hQ hk in
lemma nsb : ¬ A.sb Q.lev Q.pos ∧ Q.lev ≤ A.J := ⟨fun h => not_bad A.odd.pos hk hQ.1 (Or.inl h), Om_le A.odd.pos hk hQ.1⟩

include hk in
/-- 终块附近的 `L^J`-块的不正则程度。 -/
lemma pQ_le (hsb : ¬ A.sb Q.lev Q.pos ∧ Q.lev ≤ A.J) {P : Blk} (hP : P ∈ T.Cs) {x : E3} (h : ∀ k, |x k - ctr A.L P k| ≤ (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)) (hx : x ∈ Cq A.L Q) :
    T.pQ P ≤ A.J - Q.lev ∧ Q.lev ≤ A.J := by
  have hJ := hsb.2
  refine ⟨?_, hJ⟩
  by_contra h1
  push Not at h1
  refine hsb.1 ((T.sb_iff _ _).2 (Or.inl ⟨P, hP, by omega, by omega, ?_⟩))
  refine NN_of (x := Q) (e := (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)) h (fun k => ?_) ?_
  · have := hx k; simpa [side] using this
  · rw [T.Cs_lev P hP, pow_succ]
    have := L180 (A := A)
    have : (0 : ℝ) < (A.L : ℝ) ^ A.J := by positivity
    nlinarith

lemma up_neg {i j : ℕ} (h : i ≤ j) {e : ℝ} (he : 0 ≤ e) : ((A.L : ℝ) ^ j) ^ (-e) ≤ ((A.L : ℝ) ^ i) ^ (-e) :=
  Real.rpow_le_rpow_of_nonpos (by have := Lpos (A := A); positivity) (pow_up h) (by linarith)

include hS hQ hk O in
/-- **余项在层 `≥ 1` 的终块上。** -/
theorem Ok.Er_big {l : List (Fin 3)} (hl : l.length ≤ N) {x : E3} (hx : x ∈ Cq A.L Q) :
    |(pw l (X.Er S σ) : E3 → ℝ) x| ≤ CR (n1 X.D.ρ) Ce A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + l.length)) := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hϱ := O.ϱ1
  have hΔ := O.Δ1
  have hn := X.D.n1ρ_ge
  have hK := X.D.Kρ_ge
  have hC := O.Ce1
  have hl0 : (0 : ℝ) ≤ l.length := by positivity
  have hLe := Le_le (A := A) (Δ_len (X := X) hl)
  set e := X.D.Δ + l.length with he
  set U := ((A.L : ℝ) ^ Q.lev) ^ (-e) with hU
  have hU0 : 0 ≤ U := by positivity
  rw [Er, map_add, map_add]
  show |(pw l _ : E3 → ℝ) x + (pw l _ : E3 → ℝ) x + (pw l _ : E3 → ℝ) x| ≤ _
  rw [pw_sum_apply, pw_sum_apply, pw_sum_apply]
  have h1 : |∑ c ∈ Ef S σ, (pw l (X.Gc c.1 (σ c).2) : E3 → ℝ) x| ≤ CG A.L N * (3 * 2 ^ N) * ϱ * U := by
    refine (O.sum_big hS hQ hk _ hx (H := 3 * 2 ^ N * ϱ) (e := e) (s := 1 / 2) (by positivity) (by norm_num) (by linarith)
      (fun c _ h => pw_supp (fun y hy => Gc_supp _ hy) l h) fun c hc h => ?_).trans ?_
    · obtain ⟨_, h2, _⟩ := O.src_reg hS hQ hk hc h hx
      refine (O.Gc_le hl c _ x).trans ?_
      have h4 : X.D.om A.L (N + 2) c.1 (σ c).2 ≤ ϱ * (A.L : ℝ) ^ (1 / 2 * ((c.1.lev - Q.lev : ℕ) : ℝ)) := by
        refine (O.om2 c.1 c.2 (σ c)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have : (A.p c.1 (σ c) : ℝ) ≤ ((c.1.lev - Q.lev : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      calc _ ≤ 3 * 2 ^ N * (uu A.L c.1 ^ (-e) * (ϱ * (A.L : ℝ) ^ (1 / 2 * ((c.1.lev - Q.lev : ℕ) : ℝ)))) := by gcongr
        _ = _ := by ring
    · unfold CG
      calc _ ≤ 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ (N + 2) * (3 * 2 ^ N * ϱ) * U := by gcongr
        _ = _ := by ring
  have h2 : |∑ c ∈ Ef S σ, (pw l (X.D.it A.L c.1.lev (mc c (σ c)) (X.Fc c.1 (σ c).1)) : E3 → ℝ) x| ≤ CG A.L N * (108 * n1 X.D.ρ * 2 ^ N) * ϱ * U := by
    refine (O.sum_big hS hQ hk _ hx (H := 108 * n1 X.D.ρ * 2 ^ N * ϱ) (e := e) (s := 0) (by positivity) le_rfl (by linarith)
      (fun c _ h => pw_supp (fun y hy => Rc_supp _ hy) l h) fun c hc h => ?_).trans ?_
    · obtain ⟨_, _, h3⟩ := O.src_reg hS hQ hk hc h hx
      refine (O.Rc_le hl c _ x).trans ?_
      have h4 := O.om1 c.1 c.2 (σ c)
      have h5 := O.res_num (A.p c.1 (σ c))
      have h6 := O.w_ratio c
      have hw := O.w0
      have h7 := X.D.om_nonneg (L := A.L) (N + 2) c.1 (σ c).1
      rw [h3, zero_mul, Real.rpow_zero, mul_one]
      set m := A.p c.1 (σ c) with hm
      calc _ ≤ 108 * n1 X.D.ρ * 2 ^ N * 1 * (uu A.L c.1 ^ (-e) * (X.D.Kρ ^ m * ((A.L : ℝ) ^ m)⁻¹ ^ 2) * (ϱ * (A.L : ℝ) ^ (5 / 3 * (m : ℝ)))) := by gcongr
        _ = 108 * n1 X.D.ρ * 2 ^ N * ϱ * uu A.L c.1 ^ (-e) * (X.D.Kρ ^ m * ((A.L : ℝ) ^ m)⁻¹ ^ 2 * (A.L : ℝ) ^ (5 / 3 * (m : ℝ))) := by ring
        _ ≤ 108 * n1 X.D.ρ * 2 ^ N * ϱ * uu A.L c.1 ^ (-e) * 1 := by gcongr
        _ = _ := by ring
    · unfold CG
      calc _ ≤ 8 * (A.L : ℝ) ^ 3 * (A.L : ℝ) ^ (N + 2) * (108 * n1 X.D.ρ * 2 ^ N * ϱ) * U := by gcongr
        _ = _ := by ring
  have h3 : |∑ P ∈ T.Cs, (pw l (X.D.it A.L (A.J + 1) (mQ T P) (X.FQ P)) : E3 → ℝ) x| ≤ (3 * (A.L : ℝ)) ^ 3 * (288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N) * ϱ * U := by
    rw [← Finset.sum_filter_add_sum_filter_not T.Cs (fun P => ∀ k, |x k - ctr A.L P k| ≤ (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)),
      Finset.sum_eq_zero (s := T.Cs.filter fun P => ¬ _) fun P hP => ?_, add_zero]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * ϱ * U) fun P hP => ?_).trans ?_)
      · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hP
        obtain ⟨h6, h7⟩ := pQ_le hk (nsb hQ hk) h4 h5 hx
        refine (O.RQ_le hl h4 x).trans ?_
        have h8 : mQ T P = T.pQ P := by unfold mQ; omega
        have h9 := O.bQ1 P h4
        have h12 := O.bQ0 P
        have h10 := O.res_num (T.pQ P)
        have h11 := up_neg (A := A) h7 (e := e) (by linarith)
        rw [h8]
        set m := T.pQ P with hm
        calc _ ≤ 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * (U * (X.D.Kρ ^ m * ((A.L : ℝ) ^ m)⁻¹ ^ 2) * (ϱ * (A.L : ℝ) ^ (5 / 3 * (m : ℝ)))) := by gcongr
          _ = 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * ϱ * U * (X.D.Kρ ^ m * ((A.L : ℝ) ^ m)⁻¹ ^ 2 * (A.L : ℝ) ^ (5 / 3 * (m : ℝ))) := by ring
          _ ≤ 288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * ϱ * U * 1 := by gcongr
          _ = _ := by ring
      · rw [Finset.sum_const, nsmul_eq_mul]
        have := cnt_Cs (T := T) x
        calc _ ≤ (3 * (A.L : ℝ)) ^ 3 * (288 * n1 X.D.ρ * Ce * (A.L : ℝ) ^ 2 * 4 ^ N * ϱ * U) := by gcongr
          _ = _ := by ring
    · have h4 := (Finset.mem_filter.1 hP).2
      have hcl : IsClosed {y : E3 | ∀ k, |y k - ctr A.L P k| ≤ (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1)} := closed_box (fun k => (ctr A.L P k : ℝ)) _
      exact pw_loc hcl.isOpen_compl (fun y hy => RQ_supp hy) l x h4
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans (le_of_eq ?_))
  unfold CR; ring

/-! ### 原来的场 -/

/-- 凸集上的 Lipschitz 界。 -/
lemma lip_conv {φ : Sm} {M : ℝ} {K : Set E3} (hK : Convex ℝ K) (hM : ∀ ν, ∀ y ∈ K, |(pd ν φ : E3 → ℝ) y| ≤ M) {x y : E3} (hx : x ∈ K) (hy : y ∈ K) :
    |(φ : E3 → ℝ) y - (φ : E3 → ℝ) x| ≤ 3 * M * ‖y - x‖ := by
  have h1 : ∀ z ∈ K, ‖fderiv ℝ (φ : E3 → ℝ) z‖ ≤ 3 * M := fun z hz => by
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 z hz)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h2 : v = ∑ ν : Fin 3, v ν • ev ν := by funext k; simp [ev, Finset.sum_apply, Pi.single_apply]
    have h3 : fderiv ℝ (φ : E3 → ℝ) z v = ∑ ν : Fin 3, v ν * (pd ν φ : E3 → ℝ) z := by
      conv_lhs => rw [h2]
      rw [map_sum]; exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, smul_eq_mul]; rfl
    rw [h3, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _ν : Fin 3, ‖v‖ * M := Finset.sum_le_sum fun ν _ => by
          rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm v ν) (hM ν z hz) (abs_nonneg _) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h2 := hK.norm_image_sub_le_of_norm_fderiv_le (fun z _ => sm_diff φ z) h1 hx hy
  rwa [Real.norm_eq_abs] at h2

lemma Cq_convex (P : Blk) : Convex ℝ (Cq A.L P) := by
  have : Cq A.L P = Set.pi univ fun k => Metric.closedBall (ctr A.L P k : ℝ) ((A.L : ℝ) ^ P.lev / 2) := by
    ext x; simp [Cq, Real.dist_eq]
  rw [this]
  exact convex_pi fun k _ => convex_closedBall _ _

lemma ct_Cq (P : Blk) : (ct A.L P : E3) ∈ Cq A.L P := fun k => by
  simp only [ct, sub_self, abs_zero]; have := Lpos (A := A); positivity

lemma Cq_diam {P : Blk} {x y : E3} (hx : x ∈ Cq A.L P) (hy : y ∈ Cq A.L P) : ‖y - x‖ ≤ (A.L : ℝ) ^ P.lev := by
  have hL := Lpos (A := A)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have h1 := hx k; have h2 := hy k
  rw [abs_sub_comm] at h1
  exact (abs_sub_le _ (ctr A.L P k : ℝ) _).trans (by linarith)

include hk O in
/-- 含 `x` 的 `L^J`-块在 `Cs` 中。 -/
lemma Ok.top_mem (hsb : ¬ A.sb Q.lev Q.pos ∧ Q.lev ≤ A.J) {x : E3} (hx : x ∈ Cq A.L Q) : cof A.L A.J x ∈ T.Cs := by
  refine O.Cs_big _ rfl ⟨x, fun k => Qh_dist (cof_mem A.odd.pos A.J x) k, fun k => ?_⟩
  have h1 := hsb.1
  have h2 : 2 * |ctr A.L Q k| + side A.L Q ≤ T.ρ₀ := by
    by_contra h
    exact h1 ((T.sb_iff _ _).2 (Or.inr (Or.inr ⟨hk, k, not_le.1 h⟩)))
  have h3 : (2 : ℝ) * |(ctr A.L Q k : ℝ)| + (A.L : ℝ) ^ Q.lev ≤ T.ρ₀ := by
    have : ((2 * |ctr A.L Q k| + side A.L Q : ℤ) : ℝ) ≤ (T.ρ₀ : ℝ) := by exact_mod_cast h2
    push_cast [side] at this; exact this
  have h4 := hx k
  have h5 := abs_sub_abs_le_abs_sub (x k) (ctr A.L Q k : ℝ)
  linarith

/-- 场的常数。 -/
noncomputable def CΦ (L N : ℕ) : ℝ := CG L N + (L : ℝ) ^ (N + 2)

lemma CΦ_pos : 0 < CΦ A.L N := by unfold CΦ; have := CG_pos (A := A) (N := N); have := Lpos (A := A); positivity

include hk O in
/-- 最粗的场在终块上。 -/
lemma Ok.B_big (hsb : ¬ A.sb Q.lev Q.pos ∧ Q.lev ≤ A.J) {l : List (Fin 3)} (hl : l.length ≤ N) (hl1 : 1 ≤ l.length) {x : E3} (hx : x ∈ Cq A.L Q) :
    |(pw l X.B : E3 → ℝ) x| ≤ (A.L : ℝ) ^ (N + 2) * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + l.length)) := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hϱ := O.ϱ1
  have hP := O.top_mem hk hsb hx
  set P := cof A.L A.J x with hPd
  have ht : (0 : ℝ) < (A.L : ℝ) ^ A.J := by positivity
  have hd : ∀ k, |x k - ctr A.L P k| ≤ (A.L : ℝ) ^ A.J := fun k => by
    have := Qh_dist (cof_mem A.odd.pos A.J x) k
    exact this.trans (by show (A.L : ℝ) ^ A.J / 2 ≤ _; linarith)
  have hd' : ∀ k, |x k - ctr A.L P k| ≤ (A.L : ℝ) ^ A.J + (A.L : ℝ) ^ (A.J + 1) := fun k => (hd k).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨h1, h2⟩ := pQ_le hk hsb hP hd' hx
  refine (O.B_bd P hP l (by omega) x hd).trans ?_
  have h3 := lam_pow ht le_rfl (le_refl l.length) X.D.Δ
  rw [one_mul, one_pow, one_mul] at h3
  have hl' : (1 : ℝ) ≤ l.length := by exact_mod_cast hl1
  have h4 := geo A.large (k := Q.lev) (i := A.J) (by omega) (e := X.D.Δ + l.length) (s := 5 / 3) (by norm_num) (by have := O.Δ1; linarith)
  have h5 : bQ P ≤ ϱ * (A.L : ℝ) ^ (5 / 3 * ((A.J - Q.lev : ℕ) : ℝ)) := (O.bQ1 P hP).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by have : (T.pQ P : ℝ) ≤ ((A.J - Q.lev : ℕ) : ℝ) := by exact_mod_cast h1
                                                        linarith)) (by linarith))
  have h6 := Le_le (A := A) (Δ_len (X := X) hl)
  have h7 := O.bQ0 P
  calc _ = (((A.L : ℝ) ^ A.J) ^ (-X.D.Δ) * ((A.L : ℝ) ^ A.J)⁻¹ ^ l.length) * bQ P := by ring
    _ ≤ ((A.L : ℝ) ^ A.J) ^ (-(X.D.Δ + l.length)) * (ϱ * (A.L : ℝ) ^ (5 / 3 * ((A.J - Q.lev : ℕ) : ℝ))) := mul_le_mul h3 h5 h7 (by positivity)
    _ = ϱ * (((A.L : ℝ) ^ A.J) ^ (-(X.D.Δ + l.length)) * (A.L : ℝ) ^ (5 / 3 * ((A.J - Q.lev : ℕ) : ℝ))) := by ring
    _ ≤ ϱ * (((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + l.length)) * (A.L : ℝ) ^ (X.D.Δ + l.length) * (7 / 8) ^ (A.J + 1 - Q.lev)) := by gcongr
    _ ≤ ϱ * (((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + l.length)) * (A.L : ℝ) ^ (N + 2) * 1) := by
        gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = _ := by ring

include hS hQ hk O in
/-- **原来的场的导数在终块上。** -/
theorem Ok.Phi_big {l : List (Fin 3)} (hl : l.length ≤ N) (hl1 : 1 ≤ l.length) {x : E3} (hx : x ∈ Cq A.L Q) :
    |(pw l (X.Phi S σ) : E3 → ℝ) x| ≤ CΦ A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + l.length)) := by
  have hL := Lpos (A := A)
  have hϱ := O.ϱ1
  have hΔ := O.Δ1
  have hl' : (1 : ℝ) ≤ l.length := by exact_mod_cast hl1
  rw [Phi, map_add]
  show |(pw l X.B : E3 → ℝ) x + (pw l _ : E3 → ℝ) x| ≤ _
  rw [pw_sum_apply]
  have h1 := O.B_big hk (nsb hQ hk) hl hl1 hx
  have h2 : |∑ c ∈ Ef S σ, (pw l (X.D.Ic A.L c.1 (σ c).1) : E3 → ℝ) x| ≤ CG A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + l.length)) := by
    refine (O.sum_big hS hQ hk _ hx (H := ϱ) (e := X.D.Δ + l.length) (s := 5 / 3) (by linarith) (by norm_num) (by linarith)
      (fun c _ h => pw_supp (fun y hy => X.D.Ic_supp A.odd.pos c.1 _ fun h => hy (Bc_Sq _ h)) l h) fun c hc h => ?_).trans ?_
    · obtain ⟨_, h2, _⟩ := O.src_reg hS hQ hk hc h hx
      have hu : (0 : ℝ) < uu A.L c.1 := by positivity
      refine (X.D.om_bd A.odd.pos (N + 2) c.1 (σ c).1 l (by omega) x (mem_univ _)).trans ?_
      have h3 := lam_pow hu le_rfl (le_refl l.length) X.D.Δ
      rw [one_mul, one_pow, one_mul] at h3
      have h4 : X.D.om A.L (N + 2) c.1 (σ c).1 ≤ ϱ * (A.L : ℝ) ^ (5 / 3 * ((c.1.lev - Q.lev : ℕ) : ℝ)) := by
        refine (O.om1 c.1 c.2 (σ c)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        refine Real.rpow_le_rpow_of_exponent_le (by have := L180 (A := A); linarith) ?_
        have : (A.p c.1 (σ c) : ℝ) ≤ ((c.1.lev - Q.lev : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      have h5 := X.D.om_nonneg (L := A.L) (N + 2) c.1 (σ c).1
      calc _ = (uu A.L c.1 ^ (-X.D.Δ) * (uu A.L c.1)⁻¹ ^ l.length) * X.D.om A.L (N + 2) c.1 (σ c).1 := by ring
        _ ≤ uu A.L c.1 ^ (-(X.D.Δ + l.length)) * (ϱ * (A.L : ℝ) ^ (5 / 3 * ((c.1.lev - Q.lev : ℕ) : ℝ))) := mul_le_mul h3 h4 h5 (by positivity)
        _ = _ := by ring
    · unfold CG
      have := Le_le (A := A) (Δ_len (X := X) hl)
      gcongr
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  unfold CΦ; ring

/-- 层 `≥ k` 的场在 `Q` 的中心处的值，用于判定幅度。 -/
noncomputable def amp (X : Cpt A T) (Q : Blk) (σ : A.C → Yc) : ℝ := (X.B : E3 → ℝ) (ct A.L Q) +
  ∑ c ∈ Finset.univ.filter (fun c : A.C => Q.lev ≤ c.1.lev ∧ A.Infl c.1 Q), (X.D.Ic A.L c.1 (σ c).1 : E3 → ℝ) (ct A.L Q)

/-- 上确界的常数。 -/
noncomputable def CA (L N : ℕ) : ℝ := (L : ℝ) ^ 5 + 3 * CΦ L N

include hS hQ hk O in
/-- **原来的场在终块上的大小。** -/
theorem Ok.Phi_sup (hN : 1 ≤ N) {x : E3} (hx : x ∈ Cq A.L Q) :
    |(X.Phi S σ : E3 → ℝ) x| ≤ |amp X Q σ| + CA A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by
  have hL := Lpos (A := A)
  have hL1 := L180 (A := A)
  have hϱ := O.ϱ1
  have hΔ := O.Δ1
  have hu : (0 : ℝ) < (A.L : ℝ) ^ Q.lev := by positivity
  set y : E3 := ct A.L Q with hy
  have hyQ : y ∈ Cq A.L Q := ct_Cq Q
  -- 中心处
  have h1 : (X.Phi S σ : E3 → ℝ) y = amp X Q σ + ∑ c ∈ Ef S σ, if c.1.lev + 1 = Q.lev then (X.D.Ic A.L c.1 (σ c).1 : E3 → ℝ) y else 0 := by
    show (X.B : E3 → ℝ) y + ((∑ c ∈ Ef S σ, X.D.Ic A.L c.1 (σ c).1 : Sm) : E3 → ℝ) y = _
    rw [sm_sum_apply, amp, add_assoc, ← hy]
    congr 1
    have h2 : ∑ c ∈ Finset.univ.filter (fun c : A.C => Q.lev ≤ c.1.lev ∧ A.Infl c.1 Q), (X.D.Ic A.L c.1 (σ c).1 : E3 → ℝ) y =
        ∑ c ∈ Ef S σ, if Q.lev ≤ c.1.lev then (X.D.Ic A.L c.1 (σ c).1 : E3 → ℝ) y else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_subset_zero_on_sdiff (fun c hc => ?_) (fun c hc => ?_) fun _ _ => rfl
      · obtain ⟨_, h3, h4⟩ := Finset.mem_filter.1 hc
        exact Finset.mem_filter.2 ⟨infl_mem hS hQ.2 h3 h4, h3⟩
      · obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hc
        by_contra h5
        refine h4 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h3).2, O.Sq_infl (x := y) ?_ hyQ⟩)
        by_contra h6
        exact h5 (X.D.Ic_supp A.odd.pos c.1 _ fun h => h6 (Bc_Sq _ h))
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    by_cases h3 : (X.D.Ic A.L c.1 (σ c).1 : E3 → ℝ) y = 0
    · simp [h3]
    · have h4 : y ∈ Sq A.L c.1 := by
        by_contra h6
        exact h3 (X.D.Ic_supp A.odd.pos c.1 _ fun h => h6 (Bc_Sq _ h))
      obtain ⟨h5, _, _⟩ := O.src_reg hS hQ hk hc h4 hyQ
      by_cases h6 : Q.lev ≤ c.1.lev
      · rw [if_pos h6, if_neg (by omega), add_zero]
      · rw [if_neg h6, if_pos (by omega), zero_add]
  have h2 : |∑ c ∈ Ef S σ, if c.1.lev + 1 = Q.lev then (X.D.Ic A.L c.1 (σ c).1 : E3 → ℝ) y else 0| ≤ (A.L : ℝ) ^ 5 * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by
    set V := ϱ * ((A.L : ℝ) ^ (Q.lev - 1)) ^ (-X.D.Δ) with hV
    have hV0 : 0 ≤ V := by positivity
    refine (O.sum_lev (Ef S σ) y _ (fun i => if i = Q.lev - 1 then V else 0) (fun i => by positivity) (fun c _ h => ?_) fun c hc h => ?_).trans ?_
    · rw [X.D.Ic_supp A.odd.pos c.1 _ fun h' => h (Bc_Sq _ h'), ite_self]
    · split_ifs with h3 h4 h4
      · obtain ⟨_, h5, _⟩ := O.src_reg hS hQ hk hc h hyQ
        have h6 : A.p c.1 (σ c) = 0 := by omega
        have h7 := O.om1 c.1 c.2 (σ c)
        rw [h6, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at h7
        have h8 := X.D.om_bd A.odd.pos (N + 2) c.1 (σ c).1 [] (by simp) y (mem_univ _)
        rw [List.length_nil, pow_zero, mul_one] at h8
        refine h8.trans ?_
        rw [hV, mul_comm ϱ, ← h4]
        exact mul_le_mul_of_nonneg_left h7 (by positivity)
      · omega
      · rw [abs_zero]; exact hV0
      · rw [abs_zero]
    · have h3 : ∑ i ∈ Finset.range (A.J + 1), (if i = Q.lev - 1 then V else 0) ≤ V := by
        rw [Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, hV0]
      have h4 : ((A.L : ℝ) ^ (Q.lev - 1)) ^ (-X.D.Δ) ≤ (A.L : ℝ) ^ 2 * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by
        have e : (A.L : ℝ) ^ Q.lev = (A.L : ℝ) ^ (Q.lev - 1) * A.L := by rw [← pow_succ]; congr 1; omega
        rw [e, Real.mul_rpow (by positivity) hL.le, Real.rpow_neg hL.le]
        have h5 : (A.L : ℝ) ^ X.D.Δ ≤ (A.L : ℝ) ^ 2 := Le_le (A := A) (by have := X.D.hΔ'; push_cast; linarith)
        have h6 : 1 ≤ (A.L : ℝ) ^ 2 * ((A.L : ℝ) ^ X.D.Δ)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact h5
        have h7 : 0 ≤ ((A.L : ℝ) ^ (Q.lev - 1)) ^ (-X.D.Δ) := by positivity
        nlinarith
      calc _ ≤ (A.L : ℝ) ^ 3 * V := by gcongr
        _ ≤ (A.L : ℝ) ^ 3 * (ϱ * ((A.L : ℝ) ^ 2 * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ))) := by rw [hV]; gcongr
        _ = _ := by ring
  -- 离开中心
  have h3 := lip_conv (φ := X.Phi S σ) (Cq_convex Q) (M := CΦ A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1))) (fun ν z hz => by
    have := O.Phi_big hS hQ hk (l := [ν]) (by simpa using hN) le_rfl hz
    simpa using this) hyQ hx
  have h4 := Cq_diam hyQ hx
  have hC := CΦ_pos (A := A) (N := N)
  have h5 : 3 * (CΦ A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1))) * ‖x - y‖ ≤ 3 * CΦ A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by
    have e : ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1)) * (A.L : ℝ) ^ Q.lev = ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by
      rw [neg_add, Real.rpow_add hu, Real.rpow_neg_one]; field_simp
    calc _ ≤ 3 * (CΦ A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1))) * (A.L : ℝ) ^ Q.lev := by gcongr
      _ = 3 * CΦ A.L N * ϱ * (((A.L : ℝ) ^ Q.lev) ^ (-(X.D.Δ + 1)) * (A.L : ℝ) ^ Q.lev) := by ring
      _ = _ := by rw [e]
  have h6 : |(X.Phi S σ : E3 → ℝ) x| ≤ |(X.Phi S σ : E3 → ℝ) y| + |(X.Phi S σ : E3 → ℝ) x - (X.Phi S σ : E3 → ℝ) y| := by
    have := abs_add_le ((X.Phi S σ : E3 → ℝ) y) ((X.Phi S σ : E3 → ℝ) x - (X.Phi S σ : E3 → ℝ) y)
    simpa using this
  rw [h1] at h6
  have h7 := abs_add_le (amp X Q σ) (∑ c ∈ Ef S σ, if c.1.lev + 1 = Q.lev then (X.D.Ic A.L c.1 (σ c).1 : E3 → ℝ) y else 0)
  rw [← h1] at h6 h7
  unfold CA
  have : ((A.L : ℝ) ^ 5 + 3 * CΦ A.L N) * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) = (A.L : ℝ) ^ 5 * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) +
    3 * CΦ A.L N * ϱ * ((A.L : ℝ) ^ Q.lev) ^ (-X.D.Δ) := by ring
  rw [this]; linarith

end

end Cpt

end FC

end Flow

end ConformalPhi4
