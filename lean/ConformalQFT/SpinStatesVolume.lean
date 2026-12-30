import ConformalQFT.SpinCompact
import ConformalQFT.SpinMonotone
import ConformalQFT.SpinExp
import ConformalQFT.SpinBound
import ConformalQFT.SpinTemper
import Mathlib.Topology.Order.MonotoneConvergence

/-! Infinite-volume limits in a nonnegative field. The exponential estimates
are uniform in the volume and for the field in any bounded positive interval. -/

open MeasureTheory Set Filter Topology
namespace ConformalQFT.Lattice
namespace SpinStates
open SpinCompact

variable {s g m h : ℝ} {π : State}

lemma cube_mono {i j : ℕ} (hij : i ≤ j) : cube i ⊆ cube j := by
  intro z hz
  refine SpinTemper.mem_cube.mpr fun k => ?_
  have := SpinTemper.mem_cube.mp hz k
  omega

lemma eventually_subset (E : Finset Site) : ∀ᶠ r in atTop, E ⊆ cube r := by
  suffices ∀ᶠ r in atTop, ∀ z ∈ E, z ∈ cube r from this
  refine E.eventually_all.mpr fun z _ => ?_
  filter_upwards [eventually_ge_atTop (distance z)] with r hr
  refine SpinTemper.mem_cube.mpr fun i => ?_
  have hi : (z i).natAbs ≤ distance z :=
    Finset.single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma finite_exp (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (hh : 0 ≤ h) (b : ℝ) :
    ∃ C > (0:ℝ), ∀ E : Finset Site, ExpBound (finiteLaw s g m h E) b C := by
  obtain ⟨C,hC,hb⟩ := spin_exponential hs hg m h b
  exact ⟨C,hC,hb h ⟨hh,le_rfl⟩⟩

lemma volume_exp (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m H b : ℝ) :
    ∃ C > (0:ℝ), ∀ h ∈ Icc (0:ℝ) H, ∀ π : State,
      StateLimit (fun r => finiteLaw s g m h (cube r)) atTop π → ExpBound π b C := by
  obtain ⟨C,hC,hb⟩ := spin_exponential hs hg m H b
  refine ⟨C,hC,fun h hh π hw => limit_exp hw ?_ ?_⟩
  · exact Eventually.of_forall fun r => Griffiths.law_probability hs hg m h (cube r)
  · exact Eventually.of_forall fun r => hb h hh (cube r)

lemma volume_moment (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (hp : StateLimit (fun r => finiteLaw s g m h (cube r)) atTop π)
    {n : ℕ} (x : Fin n → Site) :
    Tendsto (fun r => ∫ σ, ∏ i, σ (x i) ∂finiteLaw s g m h (cube r)) atTop
      (𝓝 (∫ σ, ∏ i, σ (x i) ∂π)) := by
  obtain ⟨C,_,hb⟩ := finite_exp hs hg m hh 1
  exact (limit_monomial hp
    (Eventually.of_forall fun r => Griffiths.law_probability hs hg m h (cube r))
    (C := C) (Eventually.of_forall fun r => hb (cube r)) x).2

lemma moment_bdd (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (hh : 0 ≤ h)
    {n : ℕ} (x : Fin n → Site) :
    BddAbove (range (fun r => ∫ σ, ∏ i, σ (x i) ∂finiteLaw s g m h (cube r))) := by
  obtain ⟨C,_,hb⟩ := finite_exp hs hg m hh 1
  refine ⟨1 + ((2*n).factorial : ℝ) * (1 + n*C), ?_⟩
  rintro _ ⟨r,rfl⟩
  let P := finiteLaw s g m h (cube r)
  have : IsProbabilityMeasure P := Griffiths.law_probability hs hg m h (cube r)
  have hP : ExpBound P 1 C := hb _
  have h₂ := monomial_bound hP x
  have hi := h₂.integrable (monomial_continuous x)
  have h₁ : Integrable (fun _ => (1:ℝ)) P := integrable_const _
  change (∫ σ, monomial x σ ∂P) ≤ _
  calc
    _ ≤ ∫ σ, 1 + (monomial x σ)^2 ∂P := by
      refine integral_mono hi (h₁.add h₂.2.1) fun σ => ?_
      change monomial x σ ≤ 1 + (monomial x σ)^2
      nlinarith [sq_nonneg (monomial x σ - 1)]
    _ ≤ _ := by
      rw [integral_add h₁ h₂.2.1, integral_const, probReal_univ, one_smul]
      exact add_le_add_right h₂.2.2 _

end SpinStates

open SpinStates

/-- The increasing cube laws converge for every fixed nonnegative field. -/
theorem volume_limit {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ)
    {h : ℝ} (hh : 0 ≤ h) :
    ∃ π : State, StateLimit (fun n => finiteLaw s g m h (cube n)) atTop π := by
  let μ (r : ℕ) := finiteLaw s g m h (cube r)
  have hp : ∀ᶠ r in atTop, IsProbabilityMeasure (μ r) :=
    Eventually.of_forall fun r => Griffiths.law_probability hs hg m h (cube r)
  have he (b : ℝ) : ∃ C > (0:ℝ), ∀ᶠ r in atTop, SpinCompact.ExpBound (μ r) b C := by
    obtain ⟨C,hC,hb⟩ := finite_exp hs hg m hh b
    exact ⟨C,hC,Eventually.of_forall fun r => hb (cube r)⟩
  have hm (n : ℕ) (x : Fin n → Site) :
      ∃ M : ℝ, Tendsto (fun r => ∫ σ, ∏ i, σ (x i) ∂μ r) atTop (𝓝 M) := by
    have hmono : Monotone (fun r => ∫ σ, ∏ i, σ (x i) ∂μ r) :=
      fun _ _ hle => finite_mono hs hg hh le_rfl (cube_mono hle) n x
    exact ⟨_, tendsto_atTop_ciSup hmono (moment_bdd hs hg m hh x)⟩
  obtain ⟨π,hπ,_⟩ := state_of_moments μ hp he hm
  exact ⟨π,hπ⟩

theorem free_exists {s g : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) :
    ∃ π : State, Free s g m π :=
  volume_limit hs hg m (le_refl 0)

end ConformalQFT.Lattice
