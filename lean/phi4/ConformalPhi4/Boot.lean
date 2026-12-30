/-
命题 15.15：自举，数值的代入，I。
-/
import ConformalPhi4.GloZ
import ConformalPhi4.NumB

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

variable {m : Md} {v : VB m.s} {η : ℝ} {mw : ℕ} {h : HΔ m.s} {K : ℝ}

variable (m v η mw h K) in
/-- 全部常数以 `K` 为界，体积的因子以 `ρ₀` 的幂为界。 -/
structure Un : Prop where
  K2 : 2 ≤ K
  sm : SM v
  M : SMw v η mw
  hN : 2 ≤ m.s.N
  hR : (m.s.M : ℝ) + 1 ≤ m.Rg
  hℓ : Real.log (2 / Zc v) ≤ K * (m.s.ρ₀ : ℝ) ^ 3
  hCr : ∀ J ≤ m.s.J, Cr (v.low J ∅) ≤ K * (m.s.ρ₀ : ℝ) ^ 4
  hCl : (m.s.Cl.card : ℝ) ≤ K * (m.s.ρ₀ : ℝ) ^ 4
  hKs : Ks v mw h ≤ K
  hCbg : Cbg h ≤ K
  hlam : (m.s.D.lam0 m.s.L (m.s.N + 2))⁻¹ ≤ K
  hnw : nw (m.s.N + 2) ≤ K
  hg1 : Cg6 (inv_pos.2 (mul_pos two_pos (Cbg_pos h))) ≤ K
  hg2 : Cg6 (m.s.D.lam0_pos m.s.odd.pos (m.s.N + 2)) ≤ K
  hc0 : c0 m.s ≤ K
  hL : (m.s.L : ℝ) ≤ K
  hCd : Cdec m.s h (m.s.N + 5) ≤ K
  hCn : (140 : ℝ) + Cn m.s * mw ≤ K
  hη : η⁻¹ ≤ K
  hθ : θv v ≤ 1 - 1 / K

variable (m) in
/-- 步数。 -/
noncomputable def nn' : ℕ := ⌈(m.s.ρ₀ : ℝ) ^ (0.002 : ℝ)⌉₊

variable (m) in
/-- 区域的单位。 -/
def UU : ℤ := m.s.ρ₀ / 32

variable (U : Un m v η mw h K) (F : NF K (m.s.ρ₀ : ℝ)) {J : ℕ}

include F in
lemma nn_bd : (m.s.ρ₀ : ℝ) ^ (0.002 : ℝ) ≤ nn' m ∧ (nn' m : ℝ) ≤ 2 * (m.s.ρ₀ : ℝ) ^ (0.002 : ℝ) := by
  have h1 := F.f1
  have h2 : 1 ≤ (m.s.ρ₀ : ℝ) ^ (0.002 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  refine ⟨Nat.le_ceil _, ?_⟩
  have := Nat.ceil_lt_add_one (show 0 ≤ (m.s.ρ₀ : ℝ) ^ (0.002 : ℝ) by linarith)
  unfold nn'; linarith

include F in
lemma UU_bd : (m.s.ρ₀ : ℝ) / 100 ≤ UU m ∧ (UU m : ℝ) ≤ m.s.ρ₀ / 32 := by
  have h1 := F.f1
  have h2 : 32 * UU m ≤ m.s.ρ₀ := Int.mul_ediv_self_le (by norm_num)
  have h3 : m.s.ρ₀ < 32 * UU m + 32 := Int.lt_mul_ediv_self_add (by norm_num)
  have h4 : (32 : ℝ) * UU m ≤ m.s.ρ₀ := by exact_mod_cast h2
  have h5 : (m.s.ρ₀ : ℝ) < 32 * UU m + 32 := by exact_mod_cast h3
  constructor <;> linarith

include U F in
/-- 边距。 -/
lemma mar_le (hJ : (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ)) : (nn' m : ℤ) * mar m J mw (nn' m) ((m.s.ρ₀ : ℝ) ^ (0.99 : ℝ)) ≤ UU m := by
  have h1 := F.f1
  set X := (m.s.ρ₀ : ℝ) with hX
  have hX0 : 0 < X := by linarith
  have hK := U.K2
  obtain ⟨n1, n2⟩ := nn_bd F
  have hn0 : (0 : ℝ) ≤ nn' m := Nat.cast_nonneg _
  have hL := U.hL; have hL0 := m.s.L0
  have a1 : (m.s.L : ℝ) ^ (J + 1) ≤ K * X ^ (0.76 : ℝ) := by rw [pow_succ, mul_comm]; exact mul_le_mul hL hJ (by positivity) (by linarith)
  have a2 : ((mar m J mw (nn' m) (X ^ (0.99 : ℝ)) : ℤ) : ℝ) ≤ X ^ (0.99 : ℝ) + 1 + 7 * K * X ^ (0.76 : ℝ) + 2 * K ^ 2 * X ^ (0.762 : ℝ) := by
    have b1 := Int.ceil_lt_add_one (X ^ (0.99 : ℝ))
    have b2 : (nn' m : ℝ) * (((140 : ℝ) + Cn m.s * mw) * (m.s.L : ℝ) ^ (J + 1)) ≤ 2 * X ^ (0.002 : ℝ) * (K * (K * X ^ (0.76 : ℝ))) := by
      have := U.hCn
      gcongr
    have b3 : X ^ (0.002 : ℝ) * X ^ (0.76 : ℝ) = X ^ (0.762 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
    have b4 : 2 * X ^ (0.002 : ℝ) * (K * (K * X ^ (0.76 : ℝ))) = 2 * K ^ 2 * X ^ (0.762 : ℝ) := by rw [← b3]; ring
    have b5 : 5 * (m.s.L : ℝ) ^ J ≤ 5 * (K * X ^ (0.76 : ℝ)) := by
      have : X ^ (0.76 : ℝ) ≤ K * X ^ (0.76 : ℝ) := le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    unfold mar; push_cast
    linarith
  have a3 : (0 : ℝ) ≤ X ^ (0.99 : ℝ) + 1 + 7 * K * X ^ (0.76 : ℝ) + 2 * K ^ 2 * X ^ (0.762 : ℝ) := by positivity
  have a4 : (((nn' m : ℤ) * mar m J mw (nn' m) (X ^ (0.99 : ℝ)) : ℤ) : ℝ) ≤ UU m := by
    push_cast
    calc _ ≤ (nn' m : ℝ) * (X ^ (0.99 : ℝ) + 1 + 7 * K * X ^ (0.76 : ℝ) + 2 * K ^ 2 * X ^ (0.762 : ℝ)) := mul_le_mul_of_nonneg_left a2 hn0
      _ ≤ 2 * X ^ (0.002 : ℝ) * (X ^ (0.99 : ℝ) + 1 + 7 * K * X ^ (0.76 : ℝ) + 2 * K ^ 2 * X ^ (0.762 : ℝ)) := mul_le_mul_of_nonneg_right n2 a3
      _ ≤ X / 100 := F.mar
      _ ≤ _ := (UU_bd F).1
  exact_mod_cast a4

include U F in
lemma mar_le1 (hJ : (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ)) : mar m J mw (nn' m) ((m.s.ρ₀ : ℝ) ^ (0.99 : ℝ)) ≤ UU m ∧ (m.s.L : ℤ) ^ (J + 1) ≤ UU m := by
  have h1 := F.f1
  have h2 := mar_le U F hJ
  have h3 := mar_nonneg (m := m) (J := J) (mw := mw) (k := nn' m) (d := (m.s.ρ₀ : ℝ) ^ (0.99 : ℝ)) (by positivity)
  have h4 : (1 : ℤ) ≤ nn' m := by
    have h5 : 1 ≤ (m.s.ρ₀ : ℝ) ^ (0.002 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h6 : (1 : ℝ) ≤ nn' m := h5.trans (nn_bd F).1
    exact_mod_cast h6
  have h7 : mar m J mw (nn' m) ((m.s.ρ₀ : ℝ) ^ (0.99 : ℝ)) ≤ UU m := (le_mul_of_one_le_left h3 h4).trans h2
  refine ⟨h7, le_trans ?_ h7⟩
  unfold mar
  have b1 : 0 ≤ ⌈(m.s.ρ₀ : ℝ) ^ (0.99 : ℝ)⌉ := Int.ceil_nonneg (by positivity)
  push_cast
  have b2 : (0 : ℤ) ≤ 5 * (m.s.L : ℤ) ^ J := by positivity
  have b3 : (0 : ℤ) ≤ (m.s.L : ℤ) ^ (J + 1) := by positivity
  have b4 : (0 : ℤ) ≤ (nn' m : ℤ) * ((140 + (Cn m.s : ℤ) * mw) * (m.s.L : ℤ) ^ (J + 1)) := by positivity
  linarith

include U F in
/-- 每一步的条件。 -/
lemma cnd_st (hJt : J ≤ m.s.J) (hJ : (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ)) (a : ℤ) (ha : a ≤ 11) :
    Cnd m v J ∅ η mw h ((m.s.ρ₀ : ℝ) ^ (0.99 : ℝ)) ((a + 1) * UU m) (a * UU m) (nn' m) (nn' m) ∧ (((a + 1) * UU m : ℤ) : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg := by
  have h1 := F.f1
  obtain ⟨u1, u2⟩ := UU_bd F
  have hu0 : 0 ≤ UU m := by have : (0 : ℝ) ≤ UU m := by linarith
                            exact_mod_cast this
  have h2 : (a + 1) * UU m ≤ 12 * UU m := mul_le_mul_of_nonneg_right (by linarith) hu0
  have h3 : 32 * UU m ≤ m.s.ρ₀ := Int.mul_ediv_self_le (by norm_num)
  have hρ : (1000 : ℤ) ≤ m.s.ρ₀ := by exact_mod_cast h1
  refine ⟨⟨hJt, U.sm, U.M, ⟨0, by simp⟩, by linarith, by linarith, U.hR, U.hN, ?_, ?_⟩, ?_⟩
  · refine le_trans (mul_le_mul U.hCd hJ (by have := m.s.L0; positivity) (by have := U.K2; linarith)) F.d
  · have := mar_le U F hJ; linarith
  · have h4 : (((a + 1) * UU m : ℤ) : ℝ) ≤ 12 * UU m := by exact_mod_cast h2
    have h5 : ((m.s.L : ℤ) ^ (J + 1) : ℤ) ≤ UU m := (mar_le1 U F hJ).2
    have h6 : (m.s.L : ℝ) ^ (J + 1) ≤ UU m := by exact_mod_cast h5
    have h7 : (m.s.L : ℝ) ^ J ≤ (m.s.L : ℝ) ^ (J + 1) := pow_le_pow_right₀ m.s.L1.le (by omega)
    have h8 : (m.s.ρ₀ : ℝ) ≤ m.s.M := by exact_mod_cast m.s.hM
    have := U.hR
    linarith

include U F in
/-- `θ^n` 可忽略。 -/
lemma θ_sm (hJt : J ≤ m.s.J) : θv v ^ nn' m * (Real.log (2 / Zc v) + Cr (v.low J ∅)) ≤ 1 ∧ (1 / 2 : ℝ) ^ nn' m * Real.log (2 / Zc v) ≤ 1 := by
  have hK := U.K2
  have hK0 : 0 < K := by linarith
  have h1 := F.f1
  set X := (m.s.ρ₀ : ℝ) with hX
  have hρ : 0 ≤ m.s.ρ₀ := by have : (0 : ℝ) ≤ m.s.ρ₀ := by linarith
                             exact_mod_cast this
  have hCr := Cr_nonneg (v.low J ∅) (show 0 ≤ (m.lo J ∅).ρ₀ from hρ)
  have key : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 - 1 / K → θ ^ nn' m ≤ Real.exp (-(X ^ (0.002 : ℝ) / K)) := fun θ h0 h2 => by
    have h3 : θ ≤ Real.exp (-(1 / K)) := h2.trans (by have := Real.add_one_le_exp (-(1 / K)); linarith)
    refine (pow_le_pow_left₀ h0 h3 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h4 := div_le_div_of_nonneg_right (nn_bd F).1 hK0.le
    have e : (nn' m : ℝ) * -(1 / K) = -((nn' m : ℝ) / K) := by ring
    rw [e]; linarith
  have hθ := F.θ
  have hℓ := U.hℓ; have hC := U.hCr J hJt
  have hℓ0 := l2Z (v := v)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / K := by
    have : 1 / K ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK
    linarith
  constructor
  · calc _ ≤ Real.exp (-(X ^ (0.002 : ℝ) / K)) * (K * X ^ 3 + K * X ^ 4) := mul_le_mul (key _ (θv_pos v).le U.hθ) (add_le_add hℓ hC) (by linarith) (Real.exp_pos _).le
      _ ≤ 1 := hθ
  · have h5 : 0 ≤ K * X ^ 4 := by positivity
    calc _ ≤ Real.exp (-(X ^ (0.002 : ℝ) / K)) * (K * X ^ 3 + K * X ^ 4) := mul_le_mul (key _ (by norm_num) hhalf) (by linarith) hℓ0 (Real.exp_pos _).le
      _ ≤ 1 := hθ

include U F in
/-- 远处的场。 -/
lemma far_sm {j a : ℝ} (hJ : (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ j) (ha : a = 3 + (j - 0.99) * 4.38) :
    ((m.s.L : ℝ) ^ J / (m.s.ρ₀ : ℝ) ^ (0.99 : ℝ)) ^ (438 / 100 : ℝ) * Real.log (2 / Zc v) ≤ K * (m.s.ρ₀ : ℝ) ^ a := by
  have h1 := F.f1
  set X := (m.s.ρ₀ : ℝ) with hX
  have hX0 : 0 < X := by linarith
  have hL := m.s.L0
  have h2 : (m.s.L : ℝ) ^ J / X ^ (0.99 : ℝ) ≤ X ^ (j - 0.99) := by
    rw [Real.rpow_sub hX0]; exact div_le_div_of_nonneg_right hJ (by positivity)
  have h3 : ((m.s.L : ℝ) ^ J / X ^ (0.99 : ℝ)) ^ (438 / 100 : ℝ) ≤ X ^ ((j - 0.99) * 4.38) := by
    refine (Real.rpow_le_rpow (by positivity) h2 (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hX0.le]; congr 1; norm_num
  calc _ ≤ X ^ ((j - 0.99) * 4.38) * (K * X ^ 3) := mul_le_mul h3 U.hℓ l2Z (by positivity)
    _ = K * (X ^ (3 : ℝ) * X ^ ((j - 0.99) * 4.38)) := by rw [show X ^ (3 : ℝ) = X ^ 3 by exact_mod_cast Real.rpow_natCast X 3]; ring
    _ = _ := by rw [← Real.rpow_add hX0, ha]

include F in
/-- 层数。 -/
lemma J_sm (hJ : (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ)) : (J : ℝ) ≤ (m.s.ρ₀ : ℝ) ^ (0.01 : ℝ) := by
  have h1 := F.f1
  set X := (m.s.ρ₀ : ℝ) with hX
  have hX0 : 0 < X := by linarith
  refine le_trans ?_ F.lg
  rw [Real.le_log_iff_exp_le hX0]
  have h2 : Real.exp (J : ℝ) ≤ (m.s.L : ℝ) ^ J := by
    rw [← Real.exp_one_pow]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ J
    have h3 : Real.exp 1 ≤ 4 := by
      have k1 := Real.add_one_le_exp (-(1 / 2) : ℝ)
      have k2 : Real.exp 1 * (Real.exp (-(1 / 2)) * Real.exp (-(1 / 2))) = 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have k3 : (1 / 4 : ℝ) ≤ Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) := by nlinarith
      nlinarith [Real.exp_pos 1]
    have h4 : (180 : ℝ) ≤ m.s.L := by exact_mod_cast m.s.large
    linarith
  refine h2.trans (hJ.trans ?_)
  calc X ^ (0.76 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = X := Real.rpow_one X

include U F in
lemma Bst_le {j a : ℝ} (hJt : J ≤ m.s.J) (hJ : (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ j) (hj : j ≤ 0.76) (ha : a = 3 + (j - 0.99) * 4.38) :
    Bst v J ((m.s.ρ₀ : ℝ) ^ (0.99 : ℝ)) (nn' m) (nn' m) ≤ 3 + 4 * 247 ^ 3 * (m.s.ρ₀ : ℝ) ^ (0.01 : ℝ) + K * (m.s.ρ₀ : ℝ) ^ a := by
  have h1 := F.f1
  have h2 := far_sm U F hJ ha
  obtain ⟨h3, h4⟩ := θ_sm U F hJt
  have h5 := J_sm F (hJ.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hj))
  unfold Bst; linarith

include U F in
lemma nb_le (hJ : (m.s.L : ℝ) ^ J ≤ (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ)) : nb m J ≤ (2 * K + 1) ^ 3 * (m.s.ρ₀ : ℝ) ^ (0.01 : ℝ) := by
  have h5 := J_sm F hJ
  have hL := U.hL; have hL0 := m.s.L0
  unfold nb
  rw [mul_comm]
  have h1 := F.f1
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 3) h5 (Nat.cast_nonneg _) (by have := U.K2; positivity)

end

end Md

end FC

end Flow

end ConformalPhi4
