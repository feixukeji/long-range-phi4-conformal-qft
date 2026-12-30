import ConformalQFT.TwistedComparison
import ConformalQFT.TwistAgree

/-! Limit transfer with an error depending only on the stopping step.
The threshold in the outer index may vary with that step. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Observe
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
noncomputable section

lemma side_top {q L : ℕ} (hq : 0 < q) (hL : 1 < L) :
    Tendsto (side q L) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n => L^n) ?_ (tendsto_pow_atTop_atTop_of_one_lt hL)
  intro n
  rw [side_eq]
  exact Nat.le_mul_of_pos_left _ hq

lemma remaining {l : ℕ → ℕ} (ht : Tendsto l atTop atTop) (i : ℕ) :
    Tendsto (fun n => l n - i) atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (r+i))] with n hn using by omega

theorem scalar_limit {z : ℕ → ℝ} {x : ℕ → ℕ → ℂ} {y : ℕ → ℂ} {E : ℕ → ℝ}
    (he : Tendsto E atTop (𝓝 0))
    (h : ∀ i, ∀ᶠ n in atTop, ‖(z n : ℂ) - x n i‖ ≤ E i)
    (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i))) :
    ∃ r : ℝ, Tendsto z atTop (𝓝 r) ∧ Tendsto y atTop (𝓝 (r:ℂ)) := by
  have hc : CauchySeq z := by
    refine Metric.cauchySeq_iff.mpr fun δ hδ => ?_
    obtain ⟨i,hi⟩ := (he.eventually (gt_mem_nhds (show 0 < δ/3 by positivity))).exists
    have ht := Metric.tendsto_nhds.mp (hx i) (δ/6) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((h i).and ht)
    refine ⟨N,fun n hn m hm => ?_⟩
    have near (j : ℕ) (hj : N ≤ j) : dist (z j : ℂ) (y i) < δ/2 := by
      obtain ⟨h₁,h₂⟩ := hN j hj
      rw [← dist_eq_norm] at h₁
      linarith [dist_triangle (z j : ℂ) (x j i) (y i)]
    rw [dist_eq_norm,← Complex.norm_real,Complex.ofReal_sub,← dist_eq_norm]
    linarith [dist_triangle_right (z n : ℂ) (z m : ℂ) (y i),near n hn,near m hm]
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨r,hr,Metric.tendsto_nhds.mpr fun δ hδ => ?_⟩
  filter_upwards [he.eventually (gt_mem_nhds hδ)] with i hi
  rw [dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt (le_of_tendsto (((tendsto_ofReal_iff.mpr hr).sub (hx i)).norm) (h i)) hi

end
end ConformalQFT.Lattice.Mesh.Quotient.Observe
