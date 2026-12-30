import ConformalQFT.BridgeEndInput
import ConformalQFT.TwistPassRun
import ConformalPhi4.Limit.Q
import ConformalPhi4.BMS.AnalyticInput

/-! Coordinate convergence in the actual mixed norm. For the remainder
we use the norm of the difference, without choosing a topology on the
ambient space of all functions. -/
namespace ConformalQFT.Lattice.Bridge.Pass
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh (Patch restrict large_continuous)
open private BMS.potential_add from ConformalPhi4.BMSPotentialUpdate
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option Elab.async false

lemma reg_cont {X : Finset Blk} {f : Patch X → ℂ} (h : Regular f) : Continuous f := by
  obtain ⟨a,rfl⟩ := h
  exact a.smooth.continuous

lemma potential_split {X : Finset Blk} (g m : ℂ) (b : ℝ) (φ : Patch X) :
    BMS.potential Set.univ g m b φ =
      g * BMS.potential Set.univ 1 0 b φ + m * BMS.potential Set.univ 0 1 b φ := by
  have hs (t u v : ℂ) : BMS.potential Set.univ (t*u) (t*v) b φ =
      t * BMS.potential Set.univ u v b φ := by
    simp only [BMS.potential,Finset.mul_sum,← integral_const_mul]
    exact Finset.sum_congr rfl fun _ _ => integral_congr_ae (ae_of_all _ fun _ => by dsimp; ring)
  rw [← hs,← hs,BMS.potential_add]
  simp

attribute [local irreducible] BMS.potential localQ

lemma couplings (s : RG) {x : ℕ → s.Point} {v : s.Point}
    (hx : Tendsto (fun n => s.size (x n-v)) atTop (𝓝 0)) :
    Tendsto (fun n => (s.input (x n)).g) atTop (𝓝 (s.input v).g) ∧
    Tendsto (fun n => (s.input (x n)).m) atTop (𝓝 (s.input v).m) := by
  have ht (a : ℝ) : Tendsto (fun n => s.size (x n-v)*a) atTop (𝓝 0) := by
    simpa only [zero_mul] using hx.mul_const a
  have hg : Tendsto (fun n => (x n).1) atTop (𝓝 v.1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (s.coord (x n-v)).1) (ht s.a)
  have hm : Tendsto (fun n => (x n).2.1) atTop (𝓝 v.2.1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (s.coord (x n-v)).2.1) (ht s.b)
  exact ⟨((Complex.continuous_ofReal.tendsto _).comp hg).const_add _,
    (Complex.continuous_ofReal.tendsto _).comp hm⟩

lemma rem_limit (s : RG) {x : ℕ → s.Point} {v : s.Point}
    (hx : Tendsto (fun n => s.size (x n-v)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(x n).2.2.1-v.2.2.1‖) atTop (𝓝 0) := by
  have ht := hx.mul_const s.r
  rw [zero_mul] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (s.coord (x n-v)).2.2.1) ht

lemma kernel_limit (s : RG) {x : ℕ → s.Point} {v : s.Point}
    (hx : Tendsto (fun n => s.size (x n-v)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(s.input (x n)).w.data - (s.input v).w.data‖) atTop (𝓝 0) := by
  have ht := hx.mul_const s.cw
  rw [zero_mul] at ht
  simp only [RG.input,toWeighted_data]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (s.coord (x n-v)).2.2.2) ht

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) {X : Finset Blk} {φ : ℕ → Patch X} {ψ : Patch X}
    {y : ℕ → A.S.rg.Point} {z : A.S.rg.Point}

lemma potential_limit {i : ℕ} (hX : ∀ l ∈ X, l.lev = i) (c : ℝ)
    (hy : Tendsto (fun n => A.S.rg.size (y n-z)) atTop (𝓝 0))
    (hφ : Tendsto φ atTop (𝓝 ψ)) :
    Tendsto (fun n => BMS.potential Set.univ (A.S.rg.input (y n)).g
      (A.S.rg.input (y n)).m c (φ n)) atTop
      (𝓝 (BMS.potential Set.univ (A.S.rg.input z).g (A.S.rg.input z).m c ψ)) := by
  obtain ⟨hg,hm⟩ := couplings A.S.rg hy
  have ht (g m) := (((A.trace_bound hX).potential_smooth MeasurableSet.univ g m c).continuous.tendsto
    ψ).comp hφ
  rw [potential_split (A.S.rg.input z).g]
  refine Tendsto.congr (fun n => (potential_split _ _ c (φ n)).symm) ?_
  exact (hg.mul (ht 1 0)).add (hm.mul (ht 0 1))

lemma remainder_limit (hX : IsPoly P.L 0 X)
    (hy : Tendsto (fun n => A.S.rg.size (y n-z)) atTop (𝓝 0))
    (hφ : Tendsto φ atTop (𝓝 ψ)) :
    Tendsto (fun n => (A.S.rg.input (y n)).R X (φ n)) atTop
      (𝓝 ((A.S.rg.input z).R X ψ)) := by
  have hc := reg_cont ((A.S.rg.rem_class z.2.2.1).regular X hX)
  have h := ((rem_limit A.S.rg hy).div_const (ε^2)).mul
    (((large_continuous P.κ).tendsto ψ).comp hφ)
  rw [zero_div,zero_mul] at h
  refine ((hc.tendsto ψ).comp hφ).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  rw [dist_comm,dist_eq_norm]
  let R := (y n).2.2.1 - z.2.2.1
  exact Limit.value_bound ((A.S.rg.rem_class R).regular X hX) (by positivity)
    (Limit.rem_norm A R hX).1 (φ n)

end
end ConformalQFT.Lattice.Bridge.Pass
