import ConformalPhi4.Limit.Tight
import ConformalPhi4.Limit.Jensen
import ConformalPhi4.Limit.Variance

/-! 在公共支集和六阶导数球上统一初始阶段。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume

variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {D : DCutoff}
  {ε g μ R M T K C c b : ℝ} {A : D.Dynamics P ε} {r : ℕ} {f : Test}

lemma BoundedTest.sup (hf : BoundedTest R M f) (x : R3) : |f x| ≤ M := by
  have h := hf.2.2 0 (mem_mi.mpr (by simp)) (WithLp.ofLp x)
  rw [pa_zero] at h
  exact h

def testMass (R M : ℝ) := (volume.real (Metric.closedBall (0:R3) R)) * M

lemma BoundedTest.mass (hf : BoundedTest R M f) : Volume.mass (f ∘ euclid) ≤ testMass R M := by
  rw [Volume.mass,← int_R3]
  change (∫ x, |f x|) ≤ _
  let S := Metric.closedBall (0:R3) R
  have e : Function.support (fun x => |f x|) ⊆ S := by
    intro x hx
    exact hf.1 (subset_tsupport f (fun h => hx (by simp [h])))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := S) (fun x hx => by_contra fun h => hx (e h))]
  refine (integral_mono f.integrable.abs.integrableOn
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne) (fun x => hf.sup x)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]
  rfl

def varianceCost (D : DCutoff) (M T : ℝ) :=
  T * (D.supD [] * T) + T * (D.massD [] * M)

lemma raw_upper (src : SourceEstimate D P ε T C) (sh : ShiftEstimate D P ε c)
    (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (n m : ℕ) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
    (ht : mass (f ∘ euclid) ≤ T) (hC : 0 ≤ C) (hc' : 0 ≤ c)
    (hend : Terminal A g μ b (n+m)) :
    |laplace A g μ n m r f| ≤ Real.exp (varianceCost D M T / 2) *
       ((C*T+c)^m * initialCost A M r) := by
  have h := (run_evaluate src sh hc he hs n m hf hr ht hC hc' hend).2
  have hv := variance_bound D (dim_lower A) P.L1 (dim_upper A) hf.compact ht hf.sup n m
  rw [laplace,transform,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    ((le_abs_self _).trans hv) (by norm_num))) ((Complex.abs_re_le_norm _).trans h)
    (abs_nonneg _) (Real.exp_pos _).le

lemma terminal_floor (h : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    (n m : ℕ) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) :
    Real.exp (-(varianceCost D M (testMass R M) / 2)) ≤
      (terminal A g μ (n+m) (run A g μ n (blocks r) f (offset A n f) m)).re := by
  choose u hu using fun q => D.exists_cut (BMS.scalingDimension ε) P.odd.pos hg μ n m q
  have h₀ : 1 ≤ laplace A g μ n m r f := vol_jensen P.odd.pos hg hu hf.compact
    (fixed_laplace h hc hg n m hf.compact (encloses_blocks hr hf.1) hu)
  have hv := variance_bound D (dim_lower A) P.L1 (dim_upper A) hf.compact hf.mass hf.sup n m
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    ((le_abs_self _).trans hv) (by norm_num : (0:ℝ) ≤ 2)))) ?_
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm]
  exact h₀

theorem Input.initial_bounds (h : Input D P) (H : MarkInput D P K) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∀ R M : ℝ, 0 ≤ M →
      ∃ F G : ℝ, 0 < F ∧ 0 ≤ G ∧ ∀ (g μ : ℝ), A.Critical g μ → 0 < g →
      ∀ (n m : ℕ) (u : ℕ → Law),
        (∀ q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u q)) →
        ∀ f : Test, BoundedTest R M f → 1 ≤ volTransform u f ∧ volTransform u f ≤ F * G^m := by
  obtain ⟨U,hU⟩ := H.source
  obtain ⟨c,hc,hc'⟩ := H.shift
  obtain ⟨b,_,hb⟩ := h.terminal
  filter_upwards [h.single,hU,hc',hb,costs_small P 0 (d := 1) one_pos]
    with ε he hU hs ht hs'
  intro A R M hM
  let T := testMass R M
  have hT : 0 ≤ T := by unfold T testMass; positivity
  obtain ⟨r,hr⟩ := exists_nat_gt (R+2)
  let F := Real.exp (varianceCost D M T / 2) * initialCost A M r
  have hF : 0 ≤ F := by unfold F initialCost shiftCost unitCost; positivity
  have hu := (hU T hT).1
  refine ⟨F+1,U T*T+c,by positivity,by positivity,?_⟩
  intro g μ hg hp n m u hcut f hf
  have hlim := fixed_laplace he hg hp n m hf.compact (encloses_blocks hr.le hf.1) hcut
  have eq : volTransform u f = laplace A g μ n m r f := hlim.limUnder_eq
  rw [eq]
  refine ⟨vol_jensen P.odd.pos hp hcut hf.compact hlim,?_⟩
  have H₀ := raw_upper (hU T hT).2 hs hg hs'.1 hs'.2.1 n m hf hr.le hf.mass hu.le hc.le (ht A g μ hg _)
  refine ((le_abs_self _).trans H₀).trans ?_
  rw [mul_comm ((U T*T+c)^m),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end
end ConformalPhi4.Limit
