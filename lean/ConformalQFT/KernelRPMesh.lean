import ConformalQFT.OSDefinitions
import ConformalQFT.Affine
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Finite smooth partitions supported strictly inside the positive-time side. -/

open ConformalPhi4 MeasureTheory Set Filter Topology
open scoped ContDiff
namespace ConformalQFT.KernelRP
noncomputable section

abbrev SideTest := LocalTest timePlane.side

def radius (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)

lemma radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

lemma radius_le (k : ℕ) : radius k ≤ 1 :=
  div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))

lemma radius_limit : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def core (k : ℕ) : Set R3 := Metric.closedBall 0 k ∩ {x | radius k ≤ x 0}

lemma eventually_core (x : R3) (hx : 0 < x 0) : ∀ᶠ k in atTop, x ∈ core k := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖),
    radius_limit.eventually (gt_mem_nhds hx)] with k hk hk'
  exact ⟨by simpa using hk, le_of_lt hk'⟩

structure Mesh (k : ℕ) where
  size : ℕ
  node : Fin size → R3
  b : Fin size → SideTest
  nonneg : ∀ i x, 0 ≤ (b i).val x
  near : ∀ i x, (b i).val x ≠ 0 → dist (node i) x ≤ radius k
  sum_le : ∀ x, ∑ i, (b i).val x ≤ 1
  sum_eq : ∀ x ∈ core k, ∑ i, (b i).val x = 1

private lemma cover (k : ℕ) :
    ∃ m : ℕ, ∃ z : Fin m → R3, (∀ i, radius k ≤ z i 0) ∧
      ∀ x ∈ core k, ∃ i, dist x (z i) ≤ radius k / 4 := by
  have hc : IsCompact (core k) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
      (show Continuous (fun x : R3 => x 0) from PiLp.continuous_apply 2 _ 0))
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover
    (fun z : core k => Metric.ball z.val (radius k / 4)) (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (by have := radius_pos k; positivity)⟩)
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => (e.symm i).val.val, fun i => (e.symm i).val.property.2,
    fun x hx => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hs hx)
  refine ⟨e ⟨z,hz⟩, ?_⟩
  simp only [e.symm_apply_apply]
  exact (Metric.mem_ball.mp hxz).le

/-- Each bump receives the fraction left over by the preceding bumps. This makes
the sum one on the core and at most one everywhere. -/
private lemma mesh_exists (k : ℕ) : Nonempty (Mesh k) := by
  classical
  obtain ⟨m, z, hz, hcov⟩ := cover k
  have hr := radius_pos k
  let χ (i : Fin m) : ContDiffBump (z i) :=
    ⟨radius k / 4, radius k / 2, by positivity, by linarith⟩
  let w (i : Fin m) (x : R3) := χ i x * ∏ j : Fin m with j < i, (1 - χ j x)
  have hc (i) : HasCompactSupport (w i) :=
    (χ i).hasCompactSupport.mul_right (f' := fun x => ∏ j : Fin m with j < i, (1 - χ j x))
  have hd (i) : ContDiff ℝ ∞ (w i) :=
    (χ i).contDiff.mul (contDiff_prod fun j _ => contDiff_const.sub (χ j).contDiff)
  have hs (i) {x} (hx : x ∈ tsupport (w i)) : dist x (z i) ≤ radius k / 2 := by
    have hm : x ∈ tsupport (χ i) :=
      tsupport_mul_subset_left (g := fun x => ∏ j : Fin m with j < i, (1 - χ j x)) hx
    rw [(χ i).tsupport_eq] at hm
    exact Metric.mem_closedBall.mp hm
  have hb (i) : Inside timePlane.side ((hc i).toSchwartzMap (hd i)) := by
    refine ⟨hc i, fun x hx => (Plane.time_side x).mpr ?_⟩
    have h1 : dist (x 0) (z i 0) ≤ radius k / 2 :=
      (PiLp.dist_apply_le x (z i) 0).trans (hs i hx)
    rw [Real.dist_eq] at h1
    linarith [(abs_le.mp h1).1, hz i]
  have he (x : R3) : ∏ i, (1 - χ i x) = 1 - ∑ i, w i x :=
    Finset.prod_one_sub_ordered _ (fun i => χ i x)
  refine ⟨⟨m, z, fun i => ⟨(hc i).toSchwartzMap (hd i), hb i⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact fun i x => mul_nonneg (χ i).nonneg
      (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (χ j).le_one)
  · intro i x hx
    rw [dist_comm]
    exact (hs i (subset_tsupport (w i) hx)).trans (half_le_self hr.le)
  · intro x
    change ∑ i, w i x ≤ 1
    rw [← sub_nonneg, ← he]
    exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (χ i).le_one
  · intro x hx
    obtain ⟨i, hi⟩ := hcov x hx
    have hi' : χ i x = 1 := (χ i).one_of_mem_closedBall (Metric.mem_closedBall.mpr hi)
    change ∑ i, w i x = 1
    symm
    rw [← sub_eq_zero, ← he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi', sub_self])

def mesh (k : ℕ) : Mesh k := Classical.choice (mesh_exists k)

end
end ConformalQFT.KernelRP
