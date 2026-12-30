import ConformalPhi4.TheoremDStage

/-! §2.3. Removing the drift term before estimating the derivative of the quartic map. -/
open Filter Topology
namespace ConformalPhi4.BMS.RG.Shell
noncomputable section
variable {s : RG} {D K C : ℝ} (J : s.Shell) (B : s.Budget J.av D K C)
include B

lemma autonomous_xi (u : s.Point) :
    J.flow.xi u = (J.eg (s.input u)).re - s.q ^ 2 * J.av * u.1 ^ 2 := by
  rw [J.xi_eq J.av B.fix,sub_self,mul_zero,zero_mul,sub_zero]

lemma autonomous_xi_bound (u : s.Point) (hu : s.size u ≤ 1) :
    |J.flow.xi u| ≤ K * s.r := by
  have h := (s.quartic_size B.box hu).1
  have he := (J.correction _ (s.input_adm B.box hu)).1
  rw [J.autonomous_xi B]
  refine (abs_sub _ _).trans ((add_le_add ((Complex.abs_re_le_norm _).trans he) ?_).trans B.xsmall)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg s.q),abs_of_nonneg (sq_nonneg u.1)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left B.ref (sq_nonneg _))
    (sq_le_sq.mpr (h.trans (le_abs_self _))) (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans B.ref))

set_option maxHeartbeats 700000 in
lemma autonomous_xi_lip (v u : s.Point) (hv : s.size v ≤ 1/4) (hu : s.size u ≤ 1/4) :
    |J.flow.xi v - J.flow.xi u| ≤ 4 * K * s.r * s.size (v-u) := by
  have hD := (abs_nonneg _).trans B.ref
  have hx := (s.quartic_size B.box (hv.trans (by norm_num))).1
  have hy := (s.quartic_size B.box (hu.trans (by norm_num))).1
  have hd : |v.1 - u.1| ≤ s.size (v-u) * s.a := (s.coord (v-u)).1
  have he := (Complex.abs_re_le_norm _).trans (J.correction_lip B.box hu hv).1
  rw [Complex.sub_re] at he
  have hs : |s.q ^ 2 * J.av * v.1 ^ 2 - s.q ^ 2 * J.av * u.1 ^ 2| ≤
      2 * (s.q^2 * D * s.a^2) * s.size (v-u) := by
    rw [← mul_sub,sq_sub_sq,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hq := mul_le_mul ((abs_add_le _ _).trans (add_le_add hx hy)) hd
      (abs_nonneg _) (add_nonneg s.ap.le s.ap.le)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left B.ref (sq_nonneg _)) hq
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (sq_nonneg _) hD)).trans_eq (by ring)
  rw [J.autonomous_xi B,J.autonomous_xi B,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add he hs).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (s.size_nn _)
  have hq := mul_nonneg (mul_nonneg (sq_nonneg s.q) hD) (sq_nonneg s.a)
  have hxsmall := B.xsmall
  linarith only [hxsmall,hq]

/-- The constants needed in Lemma 8.1 are fixed at fixed L before ε. -/
theorem autonomous_bounds : B1314 J.flow s.L s.ε (max (4*K) C) C s.cw where
  θ_eq := rfl
  lam_eq := rfl
  cw_pos := s.wp
  xi_bd u hu := (J.autonomous_xi_bound B u hu).trans
    (mul_le_mul_of_nonneg_right ((show K ≤ 4*K by linarith [B.Knn]).trans (le_max_left _ _)) s.rp.le)
  rho_bd := J.rho_bd B
  U_bd := J.U_bd B.toRemBudget
  w_bd := J.w_bound (by linarith [B.large])
  lin_bd := J.lin_bound
  xi_lip v u hv hu := (J.autonomous_xi_lip B v u hv hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) s.rp.le) (s.size_nn _))
  rho_lip v u hv hu := by
    have hl : C ≤ max (4*K) C * (s.L:ℝ)^(3/2:ℝ) :=
      (le_max_right _ _).trans (le_mul_of_one_le_right (B.Cnn.trans (le_max_right _ _))
        (Real.one_le_rpow s.L1 (by norm_num)))
    exact (J.rho_lip B v u hv hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg s.pos.le _)) (s.size_nn _))
  U_lip := J.U_lip B.toRemBudget

theorem autonomous_contraction (hs : Small s.L s.ε (max (4*K) C) C)
    {u v : s.Point} (hu : ∀ k, s.size (J.flow.f^[k] u) ≤ 1/4)
    (hv : ∀ k, s.size (J.flow.f^[k] v) ≤ 1/4) (k : ℕ) :
    s.size (J.flow.f^[k] u - J.flow.f^[k] v) ≤ (1-s.ε)^k * s.size (u-v) :=
  orbit_contraction ((J.autonomous_bounds B).bounds B.large hs) hu hv k

end
end ConformalPhi4.BMS.RG.Shell
