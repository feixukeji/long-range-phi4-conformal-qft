/-
命题 15.15：自举，数值的代入，III，三步合成。
-/
import ConformalPhi4.Boot2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster NumB

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {η : ℝ} {mw : ℕ} {h : HΔ m.s} {K : ℝ} (U : Un m v η mw h K) (F : NF K (m.s.ρ₀ : ℝ)) {J J' : ℕ} {Λ : ℝ}

include U in
lemma Ee_le {T : ℝ} (hT : 0 ≤ T) : Ee v mw h Λ T ≤ max (Real.exp (-Λ)) (Real.exp (-(T / (2 * K)))) := by
  have hK := U.K2; have hK0 : 0 < K := by linarith
  have hKs := U.hKs
  have hKs0 := Ks_pos (v := v) (mw := mw) h
  refine max_le_max le_rfl (Real.exp_le_exp.2 (neg_le_neg ?_))
  have h2 : √(Ks v mw h) ≤ K := by
    rw [Real.sqrt_le_left hK0.le]; nlinarith
  exact div_le_div_of_nonneg_left hT (by positivity) (by linarith)

include U F in
lemma D_le (hJ : (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ)) (T : ℝ) : ((1 + √(c0 m.s) * nb m J) * T) ^ 2 ≤ (1 + K * (2 * K + 1) ^ 3 * (m.s.ρ₀ : ℝ) ^ (0.01 : ℝ)) ^ 2 * T ^ 2 := by
  have hK := U.K2; have hK0 : 0 < K := by linarith
  have hnb := nb_le U F hJ
  have hnb0 := nb_nonneg (m := m) (J := J)
  have hc0 := U.hc0
  have a1 : √(c0 m.s) ≤ K := by rw [Real.sqrt_le_left hK0.le]; nlinarith
  have a2 : 1 + √(c0 m.s) * nb m J ≤ 1 + K * (2 * K + 1) ^ 3 * (m.s.ρ₀ : ℝ) ^ (0.01 : ℝ) := by
    have := mul_le_mul a1 hnb hnb0 hK0.le
    linarith
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have := mul_nonneg (Real.sqrt_nonneg (c0 m.s)) hnb0; linarith) a2 2) (sq_nonneg T)

variable (v) in
lemma Gω_nonneg (M : ℝ) : 0 ≤ Gω v M := by
  have := Cg6_pos (m.s.D.lam0_pos m.s.odd.pos (m.s.N + 2)); have := nw_pos (m.s.N + 2); have := Zc_pos v; unfold Gω; positivity

variable (v) in
lemma Gb_nonneg (h : HΔ m.s) (M : ℝ) : 0 ≤ Gb v h M := by
  have := Cg6_pos (inv_pos.2 (mul_pos two_pos (Cbg_pos h))); have := Zc_pos v; unfold Gb; positivity

/-- 两个余项的数值。 -/
lemma two_e {A Q g E Ex : ℝ} (hA : 1 ≤ A) (hQ : 0 ≤ Q) (hg : 0 ≤ g) (h1 : A * Q ≤ E / 2) (h2 : A * g ≤ Ex / 2) (h3 : Ex ≤ E) : Q + g ≤ E ∧ A * (Q + g) ≤ E := by
  have a1 := le_mul_of_one_le_left hQ hA
  have a2 := le_mul_of_one_le_left hg hA
  constructor
  · linarith
  · rw [mul_add]; linarith

include U F in
/-- **自举的一步。** -/
theorem st1 {j j' e s Λ Λ' : ℝ} {a : ℤ} (ha : a ≤ 11) (hJt : J ≤ m.s.J) (hJ : (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ j) (hj : j ≤ 0.76) (he : e = 3 + (j - 0.99) * 4.38)
    (T0 : m.Tls J ∅ (m.WW₀ v) (ww m J mw) η ((a + 1) * UU m) (Real.exp (-Λ)) (Real.exp (-Λ))) (hJJ : J' ≤ J) (hJ2 : (m.s.ρ₀ : ℝ) ^ j' < (m.s.L : ℝ) ^ (J' + 1))
    (hB : 4 * K * (3 + 4 * 247 ^ 3 * (m.s.ρ₀ : ℝ) ^ (0.01 : ℝ) + K * (m.s.ρ₀ : ℝ) ^ e) ≤ (m.s.ρ₀ : ℝ) ^ (2 * s))
    (hTa : K * (m.s.ρ₀ : ℝ) ^ (2 * s) ≤ (m.s.ρ₀ : ℝ) ^ (4 * j'))
    (hTb : K ^ 7 * ((1 + K * (2 * K + 1) ^ 3 * (m.s.ρ₀ : ℝ) ^ (0.01 : ℝ)) ^ 2 * (m.s.ρ₀ : ℝ) ^ (2 * s)) ≤ (m.s.ρ₀ : ℝ) ^ (7 * j'))
    (hP : K * (m.s.ρ₀ : ℝ) ^ 4 * ((m.s.ρ₀ : ℝ) ^ 8 * (((2 * K + 1) ^ 3 * (m.s.ρ₀ : ℝ) ^ (0.01 : ℝ) + 1) * max (Real.exp (-Λ)) (Real.exp (-((m.s.ρ₀ : ℝ) ^ s / (2 * K)))))) ≤ Real.exp (-Λ') / 2)
    (hΛ : Λ' ≤ m.s.ρ₀) :
    m.Tls J' ∅ (m.WW₀ v) (ww m J' mw) η ((a - 2) * UU m) (Real.exp (-Λ')) (Real.exp (-Λ')) := by
  have h1 := F.f1
  have hK := U.K2; have hK0 : 0 < K := by linarith
  have hJ' : (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ) := hJ.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hj)
  obtain ⟨t1, t2⟩ := t_lo U F hJ2
  obtain ⟨g1, g2⟩ := G_le U F
  obtain ⟨C, hRg⟩ := cnd_st U F hJt hJ' a ha
  obtain ⟨m1, m2⟩ := mar_le1 U F hJ'
  have hBst := Bst_le U F hJt hJ hj he
  have hBst0 := Bst_ge (v := v) (J := J) (k := nn' m) (q := nn' m) C.hρ C.d0
  have hnb := nb_le U F hJ'
  have hnb0 := nb_nonneg (m := m) (J := J)
  have hCl := U.hCl; have hKs := U.hKs
  have hX0 : 0 < (m.s.ρ₀ : ℝ) := by linarith
  set X := (m.s.ρ₀ : ℝ) with hX
  have hX8 : (X ^ 2) ^ 4 = X ^ 8 := by ring
  have e0 : (X ^ s) ^ 2 = X ^ (2 * s) := sq_T hX0.le
  have hKX : 1 ≤ K * X ^ 4 := by
    have : 1 ≤ X ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  have hE := Ee_le (Λ := Λ) U (show 0 ≤ X ^ s by positivity)
  have hD := D_le U F hJ' (X ^ s)
  rw [e0] at hD
  set Mx := max (Real.exp (-Λ)) (Real.exp (-(X ^ s / (2 * K)))) with hMx
  have hM0 : 0 < Mx := lt_max_of_lt_left (Real.exp_pos _)
  have hEe0 := (Ee_pos (v := v) (mw := mw) (Λ := Λ) h (T := X ^ s)).le
  set nB := (2 * K + 1) ^ 3 * X ^ (0.01 : ℝ) + 1 with hnB
  have hnB1 : 1 ≤ nB := by have : 0 ≤ (2 * K + 1) ^ 3 * X ^ (0.01 : ℝ) := by positivity
                           linarith
  have hexp : Real.exp (-X) ≤ Real.exp (-Λ') := Real.exp_le_exp.2 (by linarith)
  have hQ : 0 ≤ X ^ 8 * (nB * Mx) := by positivity
  have hb := (two_e hKX hQ (Gb_nonneg v h (X ^ 2)) hP g1 hexp).1
  have hω := (two_e hKX hQ (Gω_nonneg v (X ^ 2)) hP g2 hexp).2
  have p1 : X ^ 8 * ((nb m J + 1) * Ee v mw h Λ (X ^ s)) ≤ X ^ 8 * (nB * Mx) := by
    have : nb m J + 1 ≤ nB := by linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul this hE hEe0 (by linarith)) (by positivity)
  have p2 : X ^ 8 * Ee v mw h Λ (X ^ s) ≤ X ^ 8 * (nB * Mx) :=
    mul_le_mul_of_nonneg_left (hE.trans (le_mul_of_one_le_left hM0.le hnB1)) (by positivity)
  have p3 : 4 * Ks v mw h * Bst v J (X ^ (0.99 : ℝ)) (nn' m) (nn' m) ≤ (X ^ s) ^ 2 := by
    rw [e0]
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hKs (by norm_num)) hBst (by linarith) (by positivity)) hB
  have p4 : ((1 + √(c0 m.s) * nb m J) * X ^ s) ^ 2 ≤ ((m.s.L : ℝ) ^ J') ^ 7 :=
    le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ K ^ 7)).trans (hTb.trans t1)) (by positivity)
  have p5 : (X ^ s) ^ 2 ≤ η * ww m J' mw ^ 4 := by
    rw [e0]
    exact le_of_mul_le_mul_left (hTa.trans t2) hK0
  have p6 : (m.s.Cl.card : ℝ) * ((X ^ 2) ^ 4 * Ee v mw h Λ (X ^ s) + Gω v (X ^ 2)) ≤ Real.exp (-Λ') := by
    rw [hX8]
    have q0 := Gω_nonneg v (X ^ 2)
    have q1 : 0 ≤ X ^ 8 * Ee v mw h Λ (X ^ s) + Gω v (X ^ 2) := add_nonneg (mul_nonneg (by positivity) hEe0) q0
    exact (mul_le_mul_of_nonneg_right hCl q1).trans ((mul_le_mul_of_nonneg_left (add_le_add p2 le_rfl) (by positivity)).trans hω)
  have p7 : (X ^ 2) ^ 4 * ((nb m J + 1) * Ee v mw h Λ (X ^ s)) + Gb v h (X ^ 2) ≤ Real.exp (-Λ') := by
    rw [hX8]; exact (add_le_add p1 le_rfl).trans hb
  have p8 : (a - 2) * UU m + (m.s.L : ℤ) ^ (J + 1) + mar m J mw (nn' m) (X ^ (0.99 : ℝ)) ≤ a * UU m := by linarith
  exact tls_step (T := X ^ s) (M := X ^ 2) T0 C hRg hJJ p8 (by positivity) (by positivity) (Real.exp_pos _).le p3 p4 p5 p7 p6

/-- **命题 15.15。** 存在只依赖 `K` 的 `X₀`，`ρ₀ ≥ X₀` 时，在尺度 `L^J ~ ρ₀^{0.3}` 处，中心附近的能量与坏块数的期望以只依赖参数的常数为界。 -/
theorem prop_15_15 {K : ℝ} (hK : 2 ≤ K) : ∃ X₀ : ℝ, ∀ (m : Md) (v : VB m.s) (η : ℝ) (mw : ℕ) (h : HΔ m.s), Un m v η mw h K → X₀ ≤ m.s.ρ₀ → (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ) < (m.s.L : ℝ) ^ (m.s.J + 1) →
    ∃ J ≤ m.s.J, (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ (0.3 : ℝ) ∧ (m.s.ρ₀ : ℝ) ^ (0.3 : ℝ) < (m.s.L : ℝ) ^ (J + 1) ∧ ∀ z : Pos, (∀ i, 16 * |z i| ≤ m.s.ρ₀) →
      ∫⁻ u, ENNReal.ofReal (Vq (v.low J ∅) (m.bJ J u) (Wu J ∅ (m.WW₀ v) u) z (r1 (m.lo J ∅))) ∂m.P ≤ ENNReal.ofReal (6 * k4' v mw h * Zc v) := by
  obtain ⟨X₀, hX₀⟩ := (nf_ev hK).exists_forall_of_atTop
  refine ⟨X₀, fun m v η mw h U hρ hJt => ?_⟩
  have F := hX₀ _ hρ
  have h1 := F.f1
  have hL1 := m.s.L1
  have hK0 : 0 < K := by linarith
  have hX1 : (1 : ℝ) ≤ m.s.ρ₀ := by linarith
  obtain ⟨J₀, a1, a2⟩ := ex_J hL1 (Real.one_le_rpow hX1 (show (0 : ℝ) ≤ 0.76 by norm_num))
  obtain ⟨J₁, b1, b2⟩ := ex_J hL1 (Real.one_le_rpow hX1 (show (0 : ℝ) ≤ 0.55 by norm_num))
  obtain ⟨J₂, c1, c2⟩ := ex_J hL1 (Real.one_le_rpow hX1 (show (0 : ℝ) ≤ 0.3 by norm_num))
  have o1 : (m.s.ρ₀ : ℝ) ^ (0.55 : ℝ) ≤ (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have o2 : (m.s.ρ₀ : ℝ) ^ (0.3 : ℝ) ≤ (m.s.ρ₀ : ℝ) ^ (0.55 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have l0 : J₀ ≤ m.s.J := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ hL1).1 (a1.trans_lt hJt))
  have l1 : J₁ ≤ J₀ := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ hL1).1 ((b1.trans o1).trans_lt a2))
  have l2 : J₂ ≤ J₁ := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ hL1).1 ((c1.trans o2).trans_lt b2))
  -- 第零步
  have T0 := st0 U F l0 a1 a2
  -- 第一步
  have hexp1 : (m.s.ρ₀ : ℝ) ^ (0.9 : ℝ) ≤ m.s.ρ₀ := by
    calc _ ≤ (m.s.ρ₀ : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = _ := Real.rpow_one _
  have hexp2 : (m.s.ρ₀ : ℝ) ^ (0.5 : ℝ) ≤ m.s.ρ₀ := by
    calc _ ≤ (m.s.ρ₀ : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = _ := Real.rpow_one _
  have T1 := st1 U F (a := 11) (j := 0.76) (j' := 0.55) (e := 1.9926) (s := 1.06) (Λ := m.s.ρ₀) (Λ' := (m.s.ρ₀ : ℝ) ^ (0.9 : ℝ)) le_rfl l0 a1 le_rfl (by norm_num) T0 l1 b2
    (by rw [show (2 : ℝ) * 1.06 = 2.12 by norm_num]; exact F.B0) (by rw [show (2 : ℝ) * 1.06 = 2.12 by norm_num, show (4 : ℝ) * 0.55 = 2.2 by norm_num]; exact F.T1a)
    (by rw [show (2 : ℝ) * 1.06 = 2.12 by norm_num, show (7 : ℝ) * 0.55 = 3.85 by norm_num]; exact F.T1b) F.P1 hexp1
  -- 第二步
  have T2 := st1 U F (a := 8) (j := 0.55) (j' := 0.3) (e := 1.0728) (s := 0.56) (Λ := (m.s.ρ₀ : ℝ) ^ (0.9 : ℝ)) (Λ' := (m.s.ρ₀ : ℝ) ^ (0.5 : ℝ)) (by norm_num) (l1.trans l0) b1 (by norm_num) (by norm_num) T1 l2 c2
    (by rw [show (2 : ℝ) * 0.56 = 1.12 by norm_num]; exact F.B1) (by rw [show (2 : ℝ) * 0.56 = 1.12 by norm_num, show (4 : ℝ) * 0.3 = 1.2 by norm_num]; exact F.T2a)
    (by rw [show (2 : ℝ) * 0.56 = 1.12 by norm_num, show (7 : ℝ) * 0.3 = 2.1 by norm_num]; exact F.T2b) F.P2 hexp2
  have l3 : J₂ ≤ m.s.J := l2.trans (l1.trans l0)
  have c3 : (m.s.L : ℝ) ^ J₂ ≤ (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ) := c1.trans (o2.trans o1)
  refine ⟨J₂, l3, c1, c2, fun z hz => ?_⟩
  obtain ⟨C, hRg⟩ := cnd_st U F l3 c3 5 (by norm_num)
  obtain ⟨m1, -⟩ := mar_le1 U F c3
  have hu : 32 * UU m ≤ m.s.ρ₀ ∧ m.s.ρ₀ < 32 * UU m + 32 := ⟨Int.mul_ediv_self_le (by norm_num), Int.lt_mul_ediv_self_add (by norm_num)⟩
  have hρ1 : (1000 : ℤ) ≤ m.s.ρ₀ := by exact_mod_cast h1
  have h3 := V_bd T2 (by positivity) C hRg (z := z) fun i => by have := hz i; omega
  refine h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Zc_pos v).le))
  have h4 := far_sm U F (j := 0.3) (a := -0.0222) c1 (by norm_num)
  obtain ⟨h5, h6⟩ := θ_sm U F l3
  have h7 := F.fin
  rw [mul_comm (6 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (k4_nonneg h)

end

end Md

end FC

end Flow

end ConformalPhi4
