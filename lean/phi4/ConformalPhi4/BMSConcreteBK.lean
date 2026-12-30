import ConformalPhi4.BMSFlowScalar

/-! 将 B12 的逐层估计合成为引理 14.3 所用的非自治映射界。 -/
namespace ConformalPhi4.BMS.RG
noncomputable section

variable (s : RG)
abbrev gMax := 2 * s.gbar
abbrev decay (k : ℕ) := ((s.L : ℝ) ^ (2*k))⁻¹
abbrev sqLip (D : ℝ) := s.q ^ 2 * D * (s.a * (s.gMax + s.gMax))

/-- D 同时控制参照系数、C6 误差常数和质量的二次系数。 -/
structure Budget (α D K C : ℝ) : Prop extends s.RemBudget where
  large : 65536 ≤ (s.L : ℝ)
  fix : s.q - 1 = s.q ^ 2 * α * s.gbar
  ref : |α| ≤ D
  massCoef : s.bMax ≤ D
  Cnn : 0 ≤ C
  Knn : 0 ≤ K
  xsmall : s.err + s.q ^ 2 * D * s.a ^ 2 ≤ K * s.r
  mass : s.err + s.q ^ 2 * D * s.gMax ^ 2 ≤ C * s.ε ^ (2 : ℝ)
  lip : 4 * s.err + (s.sqLip D + s.sqLip D) ≤ C * s.ε ^ (5/2 : ℝ)

private theorem sq_value {c D x M : ℝ} (q : ℝ) (hc : |c| ≤ D) (hx : |x| ≤ M) :
    |q ^ 2 * c * x ^ 2| ≤ q ^ 2 * D * M ^ 2 := by
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg q), abs_of_nonneg (sq_nonneg x)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    (sq_le_sq.mpr (hx.trans (le_abs_self _))) (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans hc))

private theorem sq_diff {c D x y M a d : ℝ} (q : ℝ) (hc : |c| ≤ D)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hd : |x-y| ≤ d * a) :
    |q ^ 2 * c * x ^ 2 - q ^ 2 * c * y ^ 2| ≤ q ^ 2 * D * (a * (M+M)) * d := by
  rw [← mul_sub, sq_sub_sq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h := mul_le_mul ((abs_add_le x y).trans (add_le_add hx hy)) hd
    (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hy))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (sq_nonneg _)) h
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans hc))).trans_eq ?_
  ring

theorem quartic_size (B : s.Box) {u : s.Point} (hu : s.size u ≤ 1) :
    |u.1| ≤ s.a ∧ |u.1| ≤ s.gMax ∧ |s.gbar + u.1| ≤ s.gMax := by
  have ha := (s.coord u).1.trans (mul_le_of_le_one_left s.ap.le hu)
  have hp := s.gp
  have ht := B.quartic
  refine ⟨ha, ?_, (abs_add_le _ _).trans ?_⟩
  · unfold gMax
    linarith
  · rw [abs_of_pos hp]
    unfold gMax
    linarith

theorem decay_unit (k : ℕ) : 0 ≤ s.decay k ∧ s.decay k ≤ 1 :=
  ⟨by unfold decay; positivity, inv_le_one_of_one_le₀ (one_le_pow₀ s.L1)⟩

variable {s} {α D K C : ℝ}
namespace Shell

variable (J : s.Shell) (B : s.Budget α D K C)
include B

theorem xi_bd {k : ℕ} (gap : |J.av - α| ≤ D * s.decay k)
    (u : s.Point) (hu : s.size u ≤ 1) :
    |J.flow.xi u| ≤ K * s.r + C * s.ε ^ (2 : ℝ) * s.decay k := by
  have h := s.quartic_size B.box hu
  have he := (J.correction _ (s.input_adm B.box hu)).1
  have hn := (norm_nonneg _).trans he
  rw [J.xi_eq α B.fix]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    ((add_le_add ((Complex.abs_re_le_norm _).trans he) (sq_value s.q B.ref h.1)).trans B.xsmall)) ?_)
  refine (sq_value s.q gap h.2.2).trans ?_
  rw [show s.q ^ 2 * (D * s.decay k) * s.gMax ^ 2 =
    s.q ^ 2 * D * s.gMax ^ 2 * s.decay k by ring]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hn).trans B.mass) (s.decay_unit k).1

theorem rho_bd (u : s.Point) (hu : s.size u ≤ 1) :
    |J.flow.rho u| ≤ C * s.ε ^ (2 : ℝ) := by
  have h := s.quartic_size B.box hu
  have he := (J.correction _ (s.input_adm B.box hu)).2
  rw [J.rho_eq]
  exact (abs_sub _ _).trans ((add_le_add ((Complex.abs_re_le_norm _).trans he)
    (sq_value s.q ((J.coefficients B.box).2.trans B.massCoef) h.2.2)).trans B.mass)

theorem xi_lip {k : ℕ} (gap : |J.av - α| ≤ D * s.decay k)
    (v u : s.Point) (hv : s.size v ≤ 1/4) (hu : s.size u ≤ 1/4) :
    |J.flow.xi v - J.flow.xi u| ≤ (K * s.r + C * s.ε ^ (5/2 : ℝ)) * s.size (v-u) := by
  have hx := s.quartic_size B.box (hv.trans (by norm_num))
  have hy := s.quartic_size B.box (hu.trans (by norm_num))
  have hd : |v.1 - u.1| ≤ s.size (v-u) * s.a := (s.coord (v-u)).1
  have hg := gap.trans (mul_le_of_le_one_right ((abs_nonneg _).trans B.ref) (s.decay_unit k).2)
  have he := (Complex.abs_re_le_norm _).trans (J.correction_lip B.box hu hv).1
  rw [Complex.sub_re] at he
  have h₁ := sq_diff s.q B.ref hx.2.1 hy.2.1 hd
  have h₂ := sq_diff s.q hg hx.2.2 hy.2.2 (show |s.gbar + v.1 - (s.gbar + u.1)| ≤ s.size (v-u) * s.a by rw [add_sub_add_left_eq_sub]; exact hd)
  rw [J.xi_eq α B.fix, J.xi_eq α B.fix]
  rw [show ∀ a b c d e f : ℝ, a-b-c-(d-e-f) = (a-d) - ((b-e)+(c-f)) by intros; ring]
  refine (abs_sub _ _).trans ((add_le_add he ((abs_add_le _ _).trans (add_le_add h₁ h₂))).trans ?_)
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (B.lip.trans
    (le_add_of_nonneg_left (mul_nonneg B.Knn s.rp.le))) (s.size_nn _)

theorem rho_lip (v u : s.Point) (hv : s.size v ≤ 1/4) (hu : s.size u ≤ 1/4) :
    |J.flow.rho v - J.flow.rho u| ≤ C * s.ε ^ (5/2 : ℝ) * s.size (v-u) := by
  have hx := s.quartic_size B.box (hv.trans (by norm_num))
  have hy := s.quartic_size B.box (hu.trans (by norm_num))
  have hd : |s.gbar + v.1 - (s.gbar + u.1)| ≤ s.size (v-u) * s.a := by
    rw [add_sub_add_left_eq_sub]
    exact (s.coord (v-u)).1
  have he := (Complex.abs_re_le_norm _).trans (J.correction_lip B.box hu hv).2
  rw [Complex.sub_re] at he
  have h₁ := sq_diff s.q ((J.coefficients B.box).2.trans B.massCoef) hx.2.2 hy.2.2 hd
  rw [J.rho_eq, J.rho_eq, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add he h₁).trans ?_)
  rw [← add_mul]
  have hp := s.gp
  have ha := s.ap
  have hD := (abs_nonneg _).trans B.ref
  have hn : 0 ≤ s.sqLip D := by unfold sqLip gMax; positivity
  exact mul_le_mul_of_nonneg_right ((add_le_add le_rfl (le_add_of_nonneg_right hn)).trans
    B.lip) (s.size_nn _)

end Shell

theorem concreteBK (J : ℕ → s.Shell) (B : s.Budget α D K C)
    (gap : ∀ k, |(J k).av - α| ≤ D * s.decay k) :
    BK (s.maps J) s.L s.ε K C s.cw where
  θ_eq _ := rfl
  lam_eq _ := rfl
  cw_pos := s.wp
  CL_nonneg := B.Cnn
  xi_bd k := (J k).xi_bd B (gap k)
  rho_bd k := (J k).rho_bd B
  U_bd k := (J k).U_bd B.toRemBudget
  w_bd k := (J k).w_bound (by linarith [B.large])
  lin_bd k := (J k).lin_bound
  xi_lip k := (J k).xi_lip B (gap k)
  rho_lip k := (J k).rho_lip B
  U_lip k := (J k).U_lip B.toRemBudget

theorem critical (J : ℕ → s.Shell) (B : s.Budget α D K C)
    (gap : ∀ k, |(J k).av - α| ≤ D * s.decay k)
    (hs : SmallK s.L s.ε K C) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
      ∀ g ∈ Set.Ioo g₁ g₂,
        let u := NonAuto.orb (fun k => (J k).flow.f)
          (ℓ ^ s.ε * g - s.gbar, ℓ ^ ((3 + s.ε) / 2) * μc g, 0, 0)
        (∀ k, s.size (u k) ≤ 1/4) ∧
        (∀ k, |(u k).1| ≤ 1/16 * s.a) ∧
        (∀ k, |(u k).2.1| ≤ C * s.ε ^ (2 : ℝ)) := by
  have hg : 1/32 * s.a < s.gbar := by linarith [B.box.quartic, s.gp]
  exact exists_scaled_critical_trajectory (concreteBK J B gap) B.large hs hℓ hg

end
end ConformalPhi4.BMS.RG
