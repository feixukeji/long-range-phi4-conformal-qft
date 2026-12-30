import ConformalPhi4.WardConstantFormula

/-! Both scalar bounds for the constant projection. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
variable {v : A.V Δ₀} (hv : RealData v.val)
  (H : A.Critical g m) (hr : A.WickReady) (hm : ModeReady P ε) (hL : (4096:ℝ)^9 ≤ P.L)
  (E : Operators A g m C B k Δ₀)

def scalarPrice (P : Plan N) := (1+N.K₁+3*N.K₁^2) * modePrice N.K₁ P.K₀

lemma scalarPrice_pos (P : Plan N) : 0 < scalarPrice P := by
  have hu := modePrice_pos P
  have hk := N.kp
  unfold scalarPrice; positivity

lemma scalar_num {c : Mode → ℝ} {a x : ℝ} (hct : |x| ≤ N.K₁)
    (h₁ : ∀ j, |c j| ≤ modePrice N.K₁ P.K₀ * a) :
    |c .scalar - x*c .square + 3*x^2*c .fourth| ≤ scalarPrice P * a := by
  have hk := N.kp
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),abs_pow]
  have h₂ := mul_le_mul hct (h₁ .square) (abs_nonneg _) hk.le
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hct 2)
    (by norm_num : (0:ℝ) ≤ 3)) (h₁ .fourth) (abs_nonneg _) (by positivity)
  refine (add_le_add (add_le_add (h₁ .scalar) h₂) h₄).trans_eq ?_
  unfold scalarPrice; ring

lemma scalar_value (g m : ℝ) (k : ℕ) (v : A.V Δ₀) :
    let x := ctAt P.L ε A.J.D.cov
    let c := fun j => A.realCoordinate g m k j v
    A.scalarMap g m k v = c .scalar - x*c .square + 3*x^2*c .fourth := by
  intro x c
  simp only [scalarMap,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

lemma coordinate_re (g m : ℝ) (k : ℕ) (v : A.V Δ₀) (j : Mode) :
    A.realCoordinate g m k j v = (A.coordinate g m k j v).re := by
  rw [realCoordinate,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,Complex.reCLM_apply]
  have hc : A.coordinateMap g m k j v = A.coordinate g m k j v := by
    simp only [coordinateMap,LinearMap.coe_mk,AddHom.coe_mk]
  rw [hc]

lemma scalar_le {r a : ℝ} (hr : 1 ≤ r) (_ha : 0 ≤ a)
    (hb : ∀ j : Mode, (P.L:ℝ)^5 * (r^j.degree * ‖A.coordinate g m k j v‖) ≤
      modePrice N.K₁ P.K₀ * a) :
    |A.scalarMap g m k v| ≤ scalarPrice P * a := by
  let U := modePrice N.K₁ P.K₀
  let x := ctAt P.L ε A.J.D.cov
  let c := fun j => A.realCoordinate g m k j v
  have h₁ (j) : |c j| ≤ U*a := by
    unfold c
    rw [coordinate_re]
    refine (Complex.abs_re_le_norm (A.coordinate g m k j v)).trans ?_
    have h₂ : 1 ≤ (P.L:ℝ)^5 := one_le_pow₀ P.L1.le
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hr (n := j.degree))).trans
      ((le_mul_of_one_le_left (mul_nonneg (pow_nonneg (zero_le_one.trans hr) _) (norm_nonneg _)) h₂).trans (hb j))
  have hdim : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hct : |x| ≤ N.K₁ := by
    unfold x
    rw [ctAt,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      P.L1.le (by linarith))).trans A.J.cp_bound
  rw [scalar_value]
  exact scalar_num (P := P) (c := c) (a := a) (x := x) hct h₁

include H hm in
theorem Critical.scalar_cost (k : ℕ) (v : A.V Δ₀) :
    |A.scalarMap g m k v| ≤ scalarPrice P * A.combined v ∧
    |A.scalarMap g m k v| ≤ scalarPrice P * Anchored.size v :=
  ⟨scalar_le A.ref_one (combined_nn _) (fun j => (H.coordinate_cost j hm k v).2),
   scalar_le (A.live_one hm) (apply_nonneg _ _) (fun j => (H.coordinate_cost j hm k v).1)⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
