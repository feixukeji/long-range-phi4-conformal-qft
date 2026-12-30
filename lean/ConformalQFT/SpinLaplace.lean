import ConformalQFT.SpinCompact
import ConformalQFT.Laplace

/-! Local Laplace limits of lattice spin laws. The doubled source gives
uniform integrability for each fixed projection, even along general filters. -/

namespace ConformalQFT.Lattice
open MeasureTheory Set Filter Topology SpinCompact

namespace SpinCompact

variable {E : Finset Site}

lemma linear_continuous (a : E → ℝ) : Continuous (linear a) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i.val)

private lemma linear_scale (a : E → ℝ) (t : ℝ) (σ : Spin) :
    linear (fun j => t * a j) σ = t * linear a σ := by
  simp only [linear, Finset.mul_sum, mul_assoc]

/-- Use the largest absolute coordinate in the support. The constant
term also covers the empty support, where the exponential equals one. -/
private lemma exp_square_le (a : E → ℝ) (σ : Spin) :
    Real.exp (linear a σ) ^ 2 ≤
      1 + ∑ i : E, Real.exp ((2 * ∑ j, |a j|) * |σ i.val|) := by
  cases isEmpty_or_nonempty E with
  | inl h => simp [linear]
  | inr h =>
    obtain ⟨i, hi, hmax⟩ := Finset.univ.exists_max_image (fun j : E => |σ j.val|)
      Finset.univ_nonempty
    have hu : linear a σ ≤ (∑ j, |a j|) * |σ i.val| := by
      rw [linear, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmax j hj) (abs_nonneg _)
    rw [sq, ← Real.exp_add, ← two_mul]
    refine le_trans ?_ ((Finset.single_le_sum
      (f := fun j : E => Real.exp ((2 * ∑ l, |a l|) * |σ j.val|))
      (fun _ _ => (Real.exp_pos _).le) hi).trans (le_add_of_nonneg_left zero_le_one))
    rw [Real.exp_le_exp, mul_assoc]
    exact mul_le_mul_of_nonneg_left hu two_pos.le

lemma laplace_second {P : State} [IsProbabilityMeasure P] (a : E → ℝ) {C : ℝ}
    (he : ExpBound P (2 * ∑ j, |a j|) C) :
    SecondBound (fun σ => Real.exp (linear a σ)) (1 + ∑ _i : E, C) P := by
  let G (i : E) (σ : Spin) := Real.exp ((2 * ∑ j, |a j|) * |σ i.val|)
  have hi (i : E) : Integrable (G i) P := (he i.val).1
  have hs : Integrable (fun σ => ∑ i, G i σ) P := integrable_finsetSum _ fun i _ => hi i
  have hg : Integrable (fun σ => 1 + ∑ i, G i σ) P := (integrable_const _).add hs
  have hf : Integrable (fun σ => Real.exp (linear a σ)^2) P := by
    refine hg.mono' ((linear_continuous a).rexp.pow 2).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact exp_square_le a σ
  refine ⟨inferInstance, hf, (integral_mono hf hg (exp_square_le a)).trans ?_⟩
  rw [integral_add (integrable_const _) hs, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun i _ => hi i]
  exact add_le_add_right (Finset.sum_le_sum fun i _ => (he i.val).2) _

variable {ι : Type} {l : Filter ι} {μ : ι → State} {P : State}

lemma eventually_laplace_second (hp : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    (he : ∀ b : ℝ, ∃ C > (0:ℝ), ∀ᶠ i in l, ExpBound (μ i) b C) (a : E → ℝ) :
    ∃ M : ℝ, ∀ᶠ i in l, SecondBound (fun σ => Real.exp (linear a σ)) M (μ i) := by
  obtain ⟨C, -, hC⟩ := he (2 * ∑ j, |a j|)
  refine ⟨1 + ∑ _i : E, C, ?_⟩
  filter_upwards [hp, hC] with i hi hi'
  exact laplace_second a hi'

/-- A weak limit preserves each real local Laplace transform under
eventual single-site exponential bounds. -/
lemma limit_laplace [l.NeBot] (hw : StateLimit μ l P)
    (hp : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    (he : ∀ b : ℝ, ∃ C > (0:ℝ), ∀ᶠ i in l, ExpBound (μ i) b C) (a : E → ℝ) :
    Integrable (fun σ => Real.exp (linear a σ)) P ∧
      Tendsto (fun i => ∫ σ, Real.exp (linear a σ) ∂μ i) l
        (𝓝 (∫ σ, Real.exp (linear a σ) ∂P)) := by
  obtain ⟨M, hb⟩ := eventually_laplace_second hp he a
  have hc := (linear_continuous a).rexp
  exact ⟨(SecondBound.of_limit hw hc hb).integrable hc, SecondBound.tendsto hw hc hb⟩

private lemma cluster_characteristic [l.NeBot] (hp : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    (he : ∀ b : ℝ, ∃ C > (0:ℝ), ∀ᶠ i in l, ExpBound (μ i) b C)
    (hl : ∀ (D : Finset Site) (a : D → ℝ), ∃ m : ℝ,
      Tendsto (fun i => ∫ σ, Real.exp (linear a σ) ∂μ i) l (𝓝 m))
    {Q : ProbabilityMeasure Spin} (hQ : MapClusterPt Q l (prob μ)) (a : E → ℝ) :
    Tendsto (fun i => ∫ σ, Complex.exp (linear a σ * Complex.I) ∂μ i) l
      (𝓝 (∫ σ, Complex.exp (linear a σ * Complex.I) ∂(Q : State))) := by
  obtain ⟨u, hu, ht⟩ := mapClusterPt_iff_ultrafilter.mp hQ
  have hpu := hp.filter_mono hu
  have heu (b : ℝ) : ∃ C > (0:ℝ), ∀ᶠ i in (u : Filter ι), ExpBound (μ i) b C := by
    obtain ⟨C, hc, hb⟩ := he b
    exact ⟨C, hc, hb.filter_mono hu⟩
  have hlim (t : ℝ) := limit_laplace (state_limit hpu ht) hpu heu (fun j => t * a j)
  refine characteristic_of_laplace (l := l) (Ω := fun _ : ι => Spin) (μ := μ)
    (X := fun _ => linear a) (ν := (Q : State)) (Y := linear a) ?_ ?_ ?_
  · intro t
    simpa only [ProbabilityTheory.integrableExpSet, mem_ofPred_eq, linear_scale] using (hlim t).1
  · intro t
    obtain ⟨_, hb⟩ := eventually_laplace_second hp he (fun j => t * a j)
    filter_upwards [hb] with i hi
    simpa only [ProbabilityTheory.integrableExpSet, mem_ofPred_eq, linear_scale] using
      hi.integrable (linear_continuous _).rexp
  · intro t
    obtain ⟨m, hm⟩ := hl E (fun j => t * a j)
    have heq := tendsto_nhds_unique (hm.mono_left hu) (hlim t).2
    rw [heq] at hm
    simpa only [ProbabilityTheory.mgf, linear_scale] using hm

end SpinCompact

lemma state_char_ext {π π' : State} [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (h : ∀ (E : Finset Site) (a : E → ℝ),
      (∫ σ, Complex.exp (linear a σ * Complex.I) ∂π) =
        ∫ σ, Complex.exp (linear a σ * Complex.I) ∂π') : π = π' := by
  classical
  refine IsProjectiveLimit.unique (P := fun E => π'.map E.restrict) ?_ (fun _ => rfl)
  intro E
  change π.map E.restrict = π'.map E.restrict
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  let a (i : E) := L (Pi.single i 1)
  have hL (σ : Spin) : L (E.restrict σ) = linear a σ := by
    have hu : E.restrict σ = ∑ i : E, σ i.val • (Pi.single i 1 : E → ℝ) := by
      funext i
      simp [Finset.restrict, Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [hu, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hm : Measurable (fun σ : Spin => E.restrict σ) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  rw [charFunDual_apply, charFunDual_apply, integral_map hm.aemeasurable (by fun_prop),
    integral_map hm.aemeasurable (by fun_prop)]
  simp only [hL]
  exact h E a

/-- Local Laplace limits determine the state on the full spin product.
All mixed moments, including repeated sites and the empty product, converge. -/
theorem state_of_laplace {ι : Type} {l : Filter ι} [l.NeBot] (μ : ι → State)
    (hp : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    (he : ∀ b : ℝ, ∃ C > (0:ℝ), ∀ᶠ i in l, ExpBound (μ i) b C)
    (hl : ∀ (E : Finset Site) (a : E → ℝ), ∃ m : ℝ,
      Tendsto (fun i => ∫ σ, Real.exp (linear a σ) ∂μ i) l (𝓝 m)) :
    ∃ π : State, StateLimit μ l π ∧ (∀ b : ℝ, ∃ C > (0:ℝ), ExpBound π b C) ∧
      (∀ (E : Finset Site) (a : E → ℝ), Integrable (fun σ => Real.exp (linear a σ)) π ∧
        Tendsto (fun i => ∫ σ, Real.exp (linear a σ) ∂μ i) l (𝓝 (∫ σ, Real.exp (linear a σ) ∂π))) ∧
      ∀ n : ℕ, ∀ x : Fin n → Site, Integrable (fun σ => ∏ j, σ (x j)) π ∧
        Tendsto (fun i => ∫ σ, ∏ j, σ (x j) ∂μ i) l (𝓝 (∫ σ, ∏ j, σ (x j) ∂π)) := by
  obtain ⟨C, hc, h₁⟩ := he 1
  have hcompact := compact_family hc
  have hmem : ∀ᶠ i in l, prob μ i ∈ closure {P : ProbabilityMeasure Spin |
      ExpBound (P : State) 1 C} := by
    filter_upwards [prob_eq hp, h₁] with i hi hi'
    apply subset_closure
    change ExpBound (prob μ i : State) 1 C
    rwa [hi]
  obtain ⟨P, _, hP⟩ := hcompact.exists_mapClusterPt_of_frequently hmem.frequently
  have ht : Tendsto (prob μ) l (𝓝 P) := by
    refine hcompact.tendsto_nhds_of_unique_mapClusterPt hmem fun Q _ hQ => ?_
    refine Subtype.ext (state_char_ext (π := (Q : State)) (π' := (P : State)) fun E a => ?_)
    exact tendsto_nhds_unique (cluster_characteristic hp he hl hQ a)
      (cluster_characteristic hp he hl hP a)
  have hw := state_limit hp ht
  refine ⟨P, hw, ?_, fun _ a => limit_laplace hw hp he a, fun _ x => limit_monomial hw hp h₁ x⟩
  intro b
  obtain ⟨B, hb, hB⟩ := he b
  exact ⟨B, hb, limit_exp hw hp hB⟩

end ConformalQFT.Lattice
