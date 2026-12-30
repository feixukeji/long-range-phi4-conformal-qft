import ConformalPhi4.WardProbeCore
import ConformalPhi4.Abstract.Thresholds

/-! A common test amplitude for the linear, quadratic and quartic
point columns. The test is fixed before the small-epsilon interval. -/
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M : ℝ} {A : D.Dynamics P ε} {r n : ℕ} {f : Test}
open Abstract (Column)
open scoped Classical

def integrand (j : Column) (A : D.Dynamics P ε) (f : Test) (n : ℕ) (x : R3) :=
  j.weight (probeMean A f n x) * j.gaussian (missing A) (probeMean A f n x)

structure Probe (D : DCutoff) (P : Plan N) (f : Test) (R M a : ℝ) : Prop where
  test : BoundedTest R M f
  nonneg : ∀ x, 0 ≤ f x
  center : 0 < f 0
  pos : 0 < a
  lower : ∀ {ε : ℝ} (A : D.Dynamics P ε) (n : ℕ) (j : Column),
    a ≤ ∫ x, integrand j A f n x

lemma gaussian_integrable (A : D.Dynamics P ε) (hf : HasCompactSupport f)
    (n : ℕ) (j : Column) : Integrable (integrand j A f n) := by
  have h₂ := probe_integrable A hf n (by decide : 2 ≠ 0)
  have h₄ := probe_integrable A hf n (by decide : 4 ≠ 0)
  unfold integrand
  cases j
  · simpa only [Column.weight,Column.gaussian,sq] using h₂
  · simpa only [Column.weight,Column.gaussian,one_mul] using h₂
  · simp only [Column.weight,Column.gaussian,one_mul]
    exact h₄.sub (h₂.const_mul (6*missing A))

lemma gaussian_scale (A : D.Dynamics P ε) (hf : HasCompactSupport f)
    (n : ℕ) (s : ℝ) (j : Column) :
    let x := ∫ u, probeMean A f n u ^ 2
    let y := ∫ u, probeMean A f n u ^ 4
    (∫ u, integrand j A (s • f) n u) =
      if j = .quartic then s^4*y - 6*missing A*s^2*x else s^2*x := by
  have h₂ := probe_integrable A hf n (by decide : 2 ≠ 0)
  have h₄ := probe_integrable A hf n (by decide : 4 ≠ 0)
  intro x y
  cases j
  · simp only [integrand,Column.weight,Column.gaussian,← sq,probe_smul,mul_pow,
      integral_const_mul,reduceCtorEq,if_false,x]
  · simp only [integrand,Column.weight,Column.gaussian,one_mul,probe_smul,mul_pow,
      integral_const_mul,reduceCtorEq,if_false,x]
  simp only [integrand,Column.weight,Column.gaussian,one_mul,probe_smul,mul_pow,if_true]
  rw [integral_sub (h₄.const_mul _) ((h₂.const_mul _).const_mul _)]
  simp only [integral_const_mul,x,y,mul_assoc]

theorem common_probe (hD : ∃ x, D.g x ≠ 0) (P : Plan N) :
    ∃ f : Test, ∃ R M a : ℝ, Probe D P f R M a := by
  have h₀ := shellTest_cpt D
  obtain ⟨R,M,hf⟩ := boundedTest_of_compact h₀
  let B := max (secondCap D P R M) (D.supD [])
  have hB : 0 ≤ B := (D.supD_nonneg _).trans (le_max_right _ _)
  let a := min (basePower D 2) (basePower D 4)
  have ha : 0 < a := lt_min (basePower_pos hD (by decide)) (basePower_pos hD (by decide))
  obtain ⟨s,hs,h⟩ := Abstract.probe_amplitude ha hB
  have hc : HasCompactSupport (s • shellTest D : Test) := by
    change HasCompactSupport (fun x => s * shellTest D x)
    exact h₀.mul_left
  obtain ⟨R',M',hf'⟩ := boundedTest_of_compact hc
  have hs' := zero_lt_one.trans_le hs
  refine ⟨_,R',M',min a 1,hf',fun x => mul_nonneg hs'.le (shell_nn D x),
    mul_pos hs' (shell_strict hD),lt_min ha zero_lt_one,?_⟩
  intro ε A n j
  have h₁ := h _ _ _ ((min_le_left _ _).trans (basePower_le A n (by decide : 2 ≠ 0)))
    ((second_le A hf n).trans (le_max_left _ _))
    ((min_le_right _ _).trans (basePower_le A n (by decide : 4 ≠ 0)))
    ((le_abs_self _).trans ((missing_bound A).trans (le_max_right _ _)))
  rw [gaussian_scale A h₀]
  split
  · exact (min_le_right _ _).trans h₁.2
  exact (min_le_left _ _).trans h₁.1

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
