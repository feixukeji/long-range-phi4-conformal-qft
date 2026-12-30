import ConformalQFT.SpinPhases
import ConformalQFT.KineticMoment

/-! The lower bound on the two-point function in the positive-field
state, first in finite volume and then in the two successive limits. -/

namespace ConformalQFT.Lattice
open MeasureTheory Set Filter Topology SpinCompact

namespace Uniqueness
open Griffiths
noncomputable section

variable {s g m h : ℝ} {E : Finset Site} {π : State}

private lemma good_covariance (hs : s ∈ Ioo (0:ℝ) 1) (hh : 0 ≤ h)
    (g m : ℝ) {n p : ℕ} (x : Fin n → Site) (y : Fin p → Site) (t : PairSpace E) :
    ∃ a, Good a (fun e => W s g m h (mix e t).1 * W s g m h (mix e t).2 *
      ((obs E x (mix e t).1 - obs E x (mix e t).2) *
       (obs E y (mix e t).1 - obs E y (mix e t).2))) := by
  let a := (anchor (halfSum E t), anchor (halfDiff E t))
  let u (e : PairSigns E) := flip e.1 (halfSum E t)
  let v (e : PairSigns E) := flip e.2 (halfDiff E t)
  have hu (i : E) : Good a (fun e => u e i) :=
    good_flip_comp _ i a (MonoidHom.fst _ _) rfl
  have hv (i : E) : Good a (fun e => v e i) :=
    good_flip_comp _ i a (MonoidHom.snd _ _) rfl
  have hw := good_weight_pair hs g (m := m) le_rfl hh u v hu hv
    (fun i e => (flip_sq e.1 _ i).trans (flip_sq a.1 _ i).symm)
    (fun i e => (flip_sq e.2 _ i).trans (flip_sq a.2 _ i).symm)
  exact ⟨a,hw.mul ((good_obs_diff u v hu hv x).mul (good_obs_diff u v hu hv y))⟩

/-- The two monomials may have common coordinates. -/
theorem finite_gks (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (m : ℝ) (E : Finset Site) {n p : ℕ} (x : Fin n → Site) (y : Fin p → Site) :
    (∫ σ, monomial x σ ∂finiteLaw s g m h E) *
        (∫ σ, monomial y σ ∂finiteLaw s g m h E) ≤
      ∫ σ, monomial (Fin.append x y) σ ∂finiteLaw s g m h E := by
  let w := W s g m h (E := E)
  let X := fun t => w t * obs E x t
  let Y := fun t => w t * obs E y t
  let Z := fun t => w t * obs E (Fin.append x y) t
  let D (t : PairSpace E) := w t.1 * w t.2 *
      ((obs E x t.1 - obs E x t.2) * (obs E y t.1 - obs E y t.2))
  have hxy (t : Space E) : obs E (Fin.append x y) t = obs E x t * obs E y t := by
    rw [obs, Fin.prod_univ_add]
    simp [obs]
  have he (t : PairSpace E) : D t =
      Z t.1 * w t.2 + w t.1 * Z t.2 - X t.1 * Y t.2 - Y t.1 * X t.2 := by
    simp only [D,X,Y,Z,hxy]
    ring
  have hw : Integrable w := weight_integrable hs hg m h E
  have hx : Integrable X := moment_integrable hs hg m h E x
  have hy : Integrable Y := moment_integrable hs hg m h E y
  have hz : Integrable Z := moment_integrable hs hg m h E _
  have hu : Integrable (fun t : PairSpace E => Z t.1 * w t.2 + w t.1 * Z t.2)
      (volume.prod volume) := (hz.mul_prod hw).add (hw.mul_prod hz)
  have hv : Integrable (fun t : PairSpace E =>
      Z t.1 * w t.2 + w t.1 * Z t.2 - X t.1 * Y t.2) (volume.prod volume) :=
    hu.sub (hx.mul_prod hy)
  have hi : Integrable D (volume.prod volume) := by
    rw [funext he]
    exact hv.sub (hy.mul_prod hx)
  have hhaar : Measure.IsAddHaarMeasure (volume.prod volume : Measure (PairSpace E)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Space E)) (volume : Measure (Space E))
  have hpos := integral_of_signs mix mix_twice hi (good_covariance hs hh g m x y)
  simp_rw [he] at hpos
  rw [integral_sub hv (hy.mul_prod hx), integral_sub hu (hx.mul_prod hy),
    integral_add (hz.mul_prod hw) (hw.mul_prod hz), integral_prod_mul, integral_prod_mul,
    integral_prod_mul, integral_prod_mul] at hpos
  have hp := partition_pos hs hg m h E
  unfold monomial
  rw [law_moment, law_moment, law_moment, div_mul_div_comm, div_le_div_iff₀
    (mul_pos hp hp) hp, ← mul_assoc, mul_le_mul_iff_left₀ hp]
  change (∫ t, X t) * (∫ t, Y t) ≤ (∫ t, Z t) * (∫ t, w t)
  linarith only [hpos]

lemma finite_pair (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (m : ℝ) (E : Finset Site) (x y : Site) :
    (∫ σ, σ x ∂finiteLaw s g m h E) * (∫ σ, σ y ∂finiteLaw s g m h E) ≤
      ∫ σ, σ x * σ y ∂finiteLaw s g m h E := by
  have he : Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) = ![x,y] := by
    funext i
    fin_cases i <;> rfl
  have hi := finite_gks hs hg hh m E (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)
  rw [he] at hi
  change _ ≤ ∫ σ, monomial ![x,y] σ ∂finiteLaw s g m h E at hi
  simpa only [monomial, Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val] using hi

lemma volume_pair (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (hp : StateLimit (fun n => finiteLaw s g m h (cube n)) atTop π) (x y : Site) :
    (∫ σ, σ x ∂π) * (∫ σ, σ y ∂π) ≤ ∫ σ, σ x * σ y ∂π := by
  have ht (z : Site) := SpinStates.volume_moment hs hg hh hp (fun _ : Fin 1 => z)
  have hxy := SpinStates.volume_moment hs hg hh hp ![x,y]
  simp only [Fin.prod_univ_one] at ht
  simp only [Fin.prod_univ_two, Matrix.cons_val] at hxy
  exact le_of_tendsto_of_tendsto ((ht x).mul (ht y)) hxy
    (Eventually.of_forall fun n => finite_pair hs hg hh m (cube n) x y)

theorem plus_exp (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π) (b : ℝ) :
    ∃ C > (0:ℝ), ExpBound π b C := by
  obtain ⟨u,hu,hw⟩ := hp
  obtain ⟨C,hC,hbound⟩ := SpinStates.volume_exp hs hg m 1 b
  refine ⟨C,hC,limit_exp hw ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using (hu t ht).1
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with t ht
    exact hbound t ⟨ht.1.le,ht.2⟩ _ (hu t ht.1)

theorem plus_pair (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π) (z : Site) :
    (∫ σ, σ 0 ∂π)^2 ≤ pair π z := by
  have heq : (∫ σ, σ z ∂π) = ∫ σ, σ 0 ∂π := by
    have ht := plus_stationary hs hg hp z
    have he := integral_map (μ := π) ht.measurable.aemeasurable
      (f := fun σ : Spin => σ 0) (measurable_pi_apply _).aestronglyMeasurable
    rw [ht.map_eq] at he
    simpa only [zero_add] using he.symm
  obtain ⟨u,hu,hw⟩ := hp
  obtain ⟨C,_,hbound⟩ := SpinStates.volume_exp hs hg m 1 1
  have hpr : ∀ᶠ t in 𝓝[>] (0:ℝ), IsProbabilityMeasure (u t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht using (hu t ht).1
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ExpBound (u t) 1 C := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with t ht
    exact hbound t ⟨ht.1.le,ht.2⟩ _ (hu t ht.1)
  have ht (x : Site) := (limit_monomial hw hpr hb (fun _ : Fin 1 => x)).2
  have hxy := (limit_monomial hw hpr hb ![0,z]).2
  simp only [monomial, Fin.prod_univ_one] at ht
  simp only [monomial, Fin.prod_univ_two, Matrix.cons_val] at hxy
  rw [sq]
  have hm := (ht 0).mul (ht z)
  rw [heq] at hm
  refine le_of_tendsto_of_tendsto hm hxy ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact volume_pair hs hg (le_of_lt ht') (hu t ht') 0 z

end
end Uniqueness
end ConformalQFT.Lattice
