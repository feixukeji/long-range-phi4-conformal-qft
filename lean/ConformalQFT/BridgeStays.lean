import ConformalQFT.BridgePair

/-! Compare a single change of shell made at opposite ends of a finite
trajectory. A bound on the final mass at each admissible prefix keeps
the trajectory in the reference box for all later times. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option Elab.async false
attribute [local irreducible] Dg RG.Shell.step

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε b m : ℝ} (A : D.Dynamics P ε) {I J : A.S.rg.Shell}
    {x : ℕ → A.S.rg.Point}

def moveCost (P : Plan N) (B : ℝ) := (P.L:ℝ)^2 * B + P.C

def earlyPath (J : A.S.rg.Shell) (x : ℕ → A.S.rg.Point) (n : ℕ) :=
  A.J.flow.f^[n] (J.flow.f (x 0))

lemma move_mass (J : A.S.rg.Shell) {y : A.S.rg.Point} (hy : A.S.rg.size y ≤ 1)
    {B : ℝ} (hm : |y.2.1| ≤ B*ε^2) : |(J.flow.f y).2.1| ≤ moveCost P B * ε^2 := by
  have h := J.rho_bd A.budget y hy
  rw [Real.rpow_two] at h
  have h₁ : A.S.rg.lam ≤ (P.L:ℝ)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le P.L1.le (by linarith [A.small.half] :
      (3+ε)/2 ≤ 2)
  have hp : 0 ≤ A.S.rg.lam := Real.rpow_nonneg (Nat.cast_nonneg _) _
  change |A.S.rg.lam * y.2.1 + J.flow.rho y| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hp]
  exact (add_le_add (mul_le_mul h₁ hm (abs_nonneg _) (sq_nonneg _)) h).trans_eq
    (by change _ + P.C * ε^2 = _; unfold moveCost; ring)

lemma xi_control (J : A.S.rg.Shell) {y : A.S.rg.Point} (hy : A.S.rg.size y ≤ 1) :
    |J.flow.xi y| ≤ (P.K+P.C)*ε^2 := by
  have ha : |J.av-A.J.av| ≤ P.cap * A.S.rg.decay 0 := by
    simp only [RG.decay,mul_zero,pow_zero,inv_one,mul_one]
    refine (abs_sub _ _).trans ?_
    rw [A.coef]
    exact (add_le_add (J.coefficients A.budget.box).1 A.S.estimates.2.2.1).trans
      ((add_mul P.K₀ N.Kr (Real.log P.L)).ge.trans
        ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))))
  have h := J.xi_bd A.budget ha y hy
  have hr : A.S.rg.r ≤ ε^2 := by
    change ε^(11/4-1/64:ℝ) ≤ ε^2
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge (show 0 < ε from A.small.pos) (by linarith [A.small.half])
      (by norm_num : (2:ℝ) ≤ 11/4-1/64)
  refine h.trans ?_
  rw [RG.decay,mul_zero,pow_zero,inv_one,mul_one,Real.rpow_two,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hr A.budget.Knn) le_rfl

lemma switch_size (J : A.S.rg.Shell) (h : Start A I b m x)
    (hg : (P.K+P.C)*ε^2 ≤ 1/8*A.S.rg.a)
    (hm : moveCost P P.C*ε^2 ≤ 1/4*A.S.rg.b) (n : ℕ) :
    A.S.rg.size (J.flow.f (x n)) ≤ 1/4 := by
  let s := A.S.rg
  have hx := (h.2.1 n).1.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have he : |J.flow.θ| ≤ 1 := by
    have h₁ : 1 ≤ s.q := Real.one_le_rpow P.L1.le A.small.pos.le
    have h₂ : s.q ≤ 2 := A.S.scales.qmax
    change |2-s.q| ≤ 1
    rw [abs_le]; constructor <;> linarith
  rw [box_iff]
  refine ⟨?_,(move_mass A J hx (h.2.2 n).2).trans hm,?_,?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h₁ := (mul_le_of_le_one_left (abs_nonneg (x n).1) he).trans (h.2.2 n).1
    exact (add_le_add h₁ ((xi_control A J hx).trans hg)).trans_eq (by ring)
  · exact (J.U_bd A.budget.toRemBudget _ hx).trans
      (mul_le_mul_of_nonneg_right ((rpow_quarter P.large).trans (by norm_num)) s.rp.le)
  · exact (J.w_bound (by linarith [A.budget.large]) _
      ((s.coord _).2.2.2.trans (mul_le_of_le_one_left s.wp.le hx))).trans_eq (mul_comm ..)

lemma stay {y : A.S.rg.Point} (hy : A.S.rg.size y ≤ 1/4) {B : ℝ}
    (hs : moveCost P B*ε^2 ≤ 1/4*A.S.rg.b)
    (h : ∀ n, (∀ i ≤ n, A.S.rg.size (A.J.flow.f^[i] y) ≤ 1/4) →
      |(A.J.flow.f^[n] y).2.1| ≤ B*ε^2) : A.stays y := by
  have hv := (A.J.autonomous_bounds A.budget).bounds P.large A.small
  have hh (n : ℕ) : ∀ i ≤ n, A.S.rg.size (A.J.flow.f^[i] y) ≤ 1/4 := by
    induction n with
    | zero => intro i hi; rw [Nat.eq_zero_of_le_zero hi]; exact hy
    | succ n ih =>
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · rw [Function.iterate_succ_apply']
        exact UV.next_box hv _ (ih n le_rfl)
          ((move_mass A A.J ((ih n le_rfl).trans (by norm_num)) (h n ih)).trans hs)
      exact ih _ (Nat.le_of_lt_succ hi)
  exact fun n => hh n n le_rfl

lemma close_paths {y z : A.S.rg.Point} (hy : A.stays y) (hz : A.stays z) :
    Tendsto (fun n => A.S.rg.size (A.J.flow.f^[n] y - A.J.flow.f^[n] z)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [A.small.half] :
    0 ≤ 1-ε) (sub_lt_self _ A.small.pos)).mul_const (A.S.rg.size (y-z))
  rw [zero_mul] at h
  exact squeeze_zero (fun _ => A.S.rg.size_nn _) (A.contraction hy hz) h

end
end ConformalQFT.Lattice.Bridge
