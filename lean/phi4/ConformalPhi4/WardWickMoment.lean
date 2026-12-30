import ConformalPhi4.WardSourceCov

/-! The exact third and fourth moments used to change Wick ordering. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}

lemma derivatives (a : ℝ) :
    let g := fun t : ℝ => Real.exp (a*t^2/2)
    iteratedDeriv 3 g 0 = 0 ∧ iteratedDeriv 4 g 0 = 3*a^2 := by
  intro g
  have dg (x : ℝ) : HasDerivAt g (a*x*g x) x := by
    have hd : HasDerivAt (fun t : ℝ => a*t^2/2) (a*x) x := by
      have heq : a*x = (a*((2:ℕ)*x^(2-1)*1))/2 := by push_cast; ring
      rw [heq]
      exact (((hasDerivAt_id' x).pow 2).const_mul a).div_const 2
    simpa only [g,mul_comm] using hd.exp
  have d₂ : iteratedDeriv 2 g = fun x => (a+a^2*x^2)*g x := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,show deriv g = _ from funext fun x => (dg x).deriv]
    funext x
    refine (((hasDerivAt_id' x).const_mul a).mul (dg x)).deriv.trans ?_
    ring
  have d₃ : iteratedDeriv 3 g = fun x => 2*a^2*x*g x + (a+a^2*x^2)*(a*x*g x) := by
    rw [iteratedDeriv_succ,d₂]
    funext x
    refine (((((hasDerivAt_id' x).pow 2).const_mul (a^2)).const_add a).mul (dg x)).deriv.trans ?_
    simp only [Pi.pow_apply]; push_cast; ring
  constructor
  · rw [d₃]; ring
  · rw [iteratedDeriv_succ,d₃]
    have h₁ := ((hasDerivAt_id' (0:ℝ)).const_mul (2*a^2)).mul (dg 0)
    have h₂ := ((((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (a^2)).const_add a).mul
      (((hasDerivAt_id' 0).const_mul a).mul (dg 0))
    refine (h₁.add h₂).deriv.trans ?_
    simp [g]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}

theorem centered_moments (hY : HasGaussianLaw Y μ) (h₀ : ∫ x, Y x ∂μ = 0) :
    (∀ j : ℕ, Integrable (fun x => Y x ^ j) μ) ∧
    (∫ x, Y x ^ 3 ∂μ) = 0 ∧ (∫ x, Y x ^ 4 ∂μ) = 3*(∫ x, Y x ^ 2 ∂μ)^2 := by
  have he := hY.map_eq_gaussianReal
  rw [h₀] at he
  have hm : 0 ∈ interior (integrableExpSet Y μ) := by
    rw [show integrableExpSet Y μ = Set.univ by
      refine Set.eq_univ_of_forall fun t => ?_
      have h := integrable_exp_mul_gaussianReal (μ := 0) (v := Var[Y;μ].toNNReal) t
      rw [← he] at h
      exact (integrable_map_measure (by fun_prop) hY.aemeasurable).mp h]
    simp
  have hh : mgf Y μ = fun t => Real.exp (Var[Y;μ]*t^2/2) := by
    funext t
    rw [mgf_gaussianReal he,zero_mul,zero_add,Real.coe_toNNReal _ (variance_nonneg _ _)]
  have hv : Var[Y;μ] = ∫ x, Y x ^ 2 ∂μ := by
    rw [variance_eq_sub hY.memLp_two,h₀]; simp
  have hd (n : ℕ) : (∫ x, Y x ^ n ∂μ) = iteratedDeriv n (mgf Y μ) 0 :=
    (iteratedDeriv_mgf_zero hm n).symm
  refine ⟨fun j => integrable_pow_of_mem_interior_integrableExpSet hm j,?_⟩
  rw [hd 3,hd 4,hh,← hv]
  exact derivatives _

end
end ConformalPhi4.BMS.Wick
