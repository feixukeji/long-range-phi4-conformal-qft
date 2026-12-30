import ConformalPhi4.Limit.Recursion

/-! (4.2)、(4.3) 以及去体积后的指数矩界。ε 的区间先于检验函数族选定。
常数投影从第 r+1 步开始，r 只依赖支集。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
open Abstract (Budget ScalarStep)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ K R M : ℝ} {A : D.Dynamics P ε} {r : ℕ} {f : Test}

lemma eventually_budget (P : Plan N) (D : DCutoff) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), P.A*ε ≤ 1 ∧ P.starCost * ε^(9/4:ℝ) ≤ 1 ∧
      ∀ A : D.Dynamics P ε, 27 * bulkCost A ≤ Real.log 2 := by
  have h := Real.log_pos one_lt_two
  filter_upwards [costs_small P 0 (d := Real.log 2 / 27) (by positivity)]
    with e he
  refine ⟨he.1,he.2.1,fun A => ?_⟩
  have hp := A.S.pos
  have hA := P.Ap
  have hC := P.Cp
  have ht := (he.2.2 _ A.S.range).1
  have hu : ENNReal.ofReal (bulkCost A) ≤ ENNReal.ofReal (Real.log 2 / 27) := by
    unfold bulkCost
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_self_add.trans ht
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ Real.log 2 / 27)).mp hu
  linarith

lemma eventually_rate (hK : 513*K < (P.L:ℝ)^Abstract.η) (b : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 513 * loss P.L K b ε (scalingDimension ε) ≤ decay P ε := by
  filter_upwards [eventually_loss P.L1 (513*b) hK,self_mem_nhdsWithin] with ε he hε
  have hp : 0 < ε := hε
  refine le_trans (le_of_eq ?_) (he (scalingDimension ε) (by unfold scalingDimension; linarith))
  unfold loss
  ring

variable (h : Input D P) (hm : MarkInput D P K) (hK : 0 ≤ K)
  (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4))

include h hm hK hl hw hw'

theorem Input.scalar :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∀ R M : ℝ, 0 ≤ M →
      ∃ J B : ℝ, Budget J (s P ε) (decay P ε) ∧ ∀ r : ℕ, R+2 ≤ (r:ℝ) →
      ∀ (g μ : ℝ), A.Critical g μ → 0 < g → ∀ n (f : Test), BoundedTest R M f →
      ∃ a d : ℕ → ℝ, ScalarStep J (s P ε) (decay P ε) 1 a d ∧
        |a 0| + d 0 ≤ 2 * ((B)^(r+1) * initialCost A M r) ∧
        ∀ i, |bracket A g μ n r f (r+1+i) - a i| ≤ d i := by
  obtain ⟨U,hU⟩ := hm.source
  obtain ⟨C,hC,hsh⟩ := hm.shift
  obtain ⟨c,_,hp⟩ := hm.projection
  obtain ⟨b,hb,hr⟩ := rest_bound D hw hw'
  obtain ⟨B,_,ht⟩ := h.terminal
  have hsmall : ∀ᶠ e in 𝓝[>] (0:ℝ), B*e ≤ 1/4 :=
    eventually_nhdsWithin_of_eventually_nhds (((continuous_const.mul continuous_id :
      Continuous fun x : ℝ => B*x).tendsto 0).eventually_le_const (by norm_num))
  filter_upwards [h.single,hU,hsh,hp,hr,ht,hsmall,eventually_rate hl b,
    price_small P,eventually_budget P D] with e h₀ hU hsh hp hr ht hB hrate hpr he
  intro A R M hM
  let T := testMass R M
  have hT : 0 ≤ T := by unfold T testMass; positivity
  have hu := (hU T hT).1
  have hj : 1 ≤ sourceConstant (U T) T := by
    unfold sourceConstant; linarith [mul_nonneg hu.le hT]
  exact ⟨_,U T*T+C,budget A hj,fun r hR g μ hc hg n f hf =>
    recursion h₀ (hU T hT).2 hsh hp hr hc hg he.1 hK hb.le hu.le hC.le he.2.1 hpr
      (he.2.2 A) (ht A g μ hc) hB hrate n hf hR hf.mass⟩

theorem Input.tail :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∀ R M : ℝ, 0 ≤ M →
      ∀ r : ℕ, R+2 ≤ (r:ℝ) → ∃ F ≥ (0:ℝ),
      ∀ (g μ : ℝ), A.Critical g μ → 0 < g → ∀ n (f : Test), BoundedTest R M f →
      ∃ (a d : ℕ → ℝ) (z : ℝ), Tendsto a atTop (𝓝 z) ∧ ∀ i,
        |bracket A g μ n r f (r+1+i) - a i| ≤ d i ∧
        d i + |a i - z| ≤ F * decay P ε ^ i := by
  filter_upwards [h.scalar hm hK hl hw hw'] with ε hε
  intro A R M hM r hR
  obtain ⟨J,B,hb,ht⟩ := hε A R M hM
  let G := 2 * (B^(r+1) * initialCost A M r)
  let F := (Budget.fast J (s P ε) (decay P ε) + Budget.inc J (s P ε) (decay P ε) /
    (1-decay P ε)) * G
  refine ⟨|F|,abs_nonneg _,fun g μ hc hg n f hf => ?_⟩
  obtain ⟨a,d,hs,h₀,ha⟩ := ht r hR g μ hc hg n f hf
  obtain ⟨z,hz,hz'⟩ := hb.tail hs zero_le_one le_rfl h₀
  refine ⟨a,d,z,hz,fun i => ⟨ha i,?_⟩⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self F) (pow_nonneg hb.rp.le _))
  refine (add_le_add (hb.remainder hs zero_le_one le_rfl h₀ i) (hz' i)).trans_eq ?_
  unfold F G
  ring

theorem Input.uniform_laplace :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∀ R M : ℝ, 0 ≤ M →
      ∃ F : ℝ, ∀ (g μ : ℝ), A.Critical g μ → 0 < g →
        ∀ (n m : ℕ) (u : ℕ → Law),
          (∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (u q)) →
          ∀ f : Test, BoundedTest R M f → 1 ≤ volTransform u f ∧ volTransform u f ≤ F := by
  filter_upwards [h.scalar hm hK hl hw hw',h.initial_bounds hm,h.single] with ε hε hi h₀
  intro A R M hM
  obtain ⟨J,B,hb,ht⟩ := hε A R M hM
  obtain ⟨F,G,hF,hG,hfg⟩ := hi A R M hM
  obtain ⟨r,hr⟩ := exists_nat_gt (R+2)
  let E := 2 * (B^(r+1) * initialCost A M r)
  let V := Real.exp (varianceCost D M (testMass R M) / 2)
  refine ⟨max (F * (max G 1)^(r+1)) (V * (Budget.amp J (s P ε) (decay P ε) * E)),?_⟩
  intro g μ hc hg n m u hcut f hf
  obtain ⟨h₁,h₂⟩ := hfg g μ hc hg n m u hcut f hf
  refine ⟨h₁,?_⟩
  rcases le_total m (r+1) with hle|hle
  · apply le_max_of_le_left
    exact h₂.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hG (le_max_left _ _) m).trans
      (pow_le_pow_right₀ (le_max_right _ _) hle)) hF.le)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨a,d,ha,hd,hz⟩ := ht r hr.le g μ hc hg n f hf
  have h3 : |bracket A g μ n r f (r+1+i)| ≤ Budget.amp J (s P ε) (decay P ε) * E := by
    have he := abs_add_le (bracket A g μ n r f (r+1+i) - a i) (a i)
    rw [sub_add_cancel,add_comm |_-_|] at he
    exact he.trans ((add_le_add le_rfl (hz i)).trans (hb.growth ha zero_le_one le_rfl hd i))
  apply le_max_of_le_right
  have eq : volTransform u f = laplace A g μ n (r+1+i) r f :=
    (fixed_laplace h₀ hc hg n _ hf.compact (encloses_blocks hr.le hf.1) hcut).limUnder_eq
  rw [eq]
  have hv := variance_bound D (dim_lower A) P.L1 (dim_upper A) hf.compact hf.mass hf.sup n (r+1+i)
  refine le_trans (le_abs_self _) ?_
  rw [laplace,transform,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    ((le_abs_self _).trans hv) (by norm_num))) h3 (abs_nonneg _) (Real.exp_pos _).le

end
end ConformalPhi4.Limit
