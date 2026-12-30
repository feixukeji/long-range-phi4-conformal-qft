import ConformalPhi4.Volume.WindowCompare

/-! The terminal ratio of the autonomous flow and its thermodynamic limit. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {a r s d : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {X Y : Finset Blk}

def rInfinite (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (X : Finset Blk) :=
  limUnder atTop (fun s => plainRatio A g m n (window s) X)

variable (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ)

include room hc

omit [NeZero P.L] in
theorem window_limit (hx : ∀ x ∈ X, x.lev = 0) :
    Tendsto (fun s => plainRatio A g m n (window s) X) atTop (𝓝 (rInfinite A g m n X)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  rw [Metric.cauchySeq_iff]
  intro e he
  obtain ⟨r,hr⟩ := (window_eventually hx).exists
  obtain ⟨d,hd⟩ := ((boundary_vanish P ε X).eventually (gt_mem_nhds (half_pos he))).exists
  let s := r+d+1
  have h (k : ℕ) (hk : s ≤ k) :
      dist (plainRatio A g m n (window k) X) (plainRatio A g m n (window s) X) < e/2 := by
    rw [Real.dist_eq]
    exact (plain_compare room hc n (window_lev k) hr le_rfl (window_mono hk)).trans_lt hd
  exact ⟨s,fun i hi j hj => (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add (h i hi) (h j hj)).trans_eq (add_halves _))⟩

omit [NeZero P.L] in
theorem infinite_compare (hx : X ⊆ window r) (hs : r+d+1 ≤ s) :
    |rInfinite A g m n X - plainRatio A g m n (window s) X| ≤ boundaryCost P ε X d := by
  have ht := window_limit room hc n (fun x h => window_lev _ x (hx h))
  refine le_of_tendsto ((ht.sub_const _).abs) ?_
  filter_upwards [eventually_ge_atTop s] with k hk
  exact plain_compare room hc n (window_lev _) hx hs (window_mono hk)

theorem terminal_error (ha : 29 ≤ a) (hx : X ⊆ window r)
    (hs : r+d+1 ≤ s) (has : 2*s+2 ≤ a) :
    |terminal a A g m n (project a X) - rInfinite A g m n X| ≤ 2 * boundaryCost P ε X d := by
  rw [two_mul]
  refine (abs_sub_le _ (plainRatio A g m n (window s) X) _).trans
    (add_le_add (torus_compare room hc n ha hx hs has) ?_)
  rw [abs_sub_comm]
  exact infinite_compare room hc n hx hs

theorem terminal_limit (hx : ∀ x ∈ X, x.lev = 0) :
    Tendsto (fun q : ℕ => terminal (q+3) A g m n (project (q+3) X))
      atTop (𝓝 (rInfinite A g m n X)) := by
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  obtain ⟨r,hr⟩ := (window_eventually hx).exists
  obtain ⟨d,hd⟩ := ((boundary_vanish P ε X).eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [eventually_ge_atTop (2*(r+d+1)+29)] with q hq
  rw [Real.dist_eq]
  exact (terminal_error room hc n (by omega) hr (s := r+d+1) (d := d) le_rfl (by omega)).trans_lt
    (by linarith)

omit [NeZero P.L] in
theorem infinite_bounds (hx : ∀ x ∈ X, x.lev = 0) :
    let r := rInfinite A g m n
    0 < r X ∧ r X ≤ 2^X.card ∧
      |r X - 1| ≤ 2^X.card * (2/Real.log 2) * (P.coeff*ε + 6*endCost P ε) := by
  intro r
  have ht := window_limit room hc n hx
  have hs := window_eventually hx
  have hn := mul_nonneg P.coeff_pos.le A.S.small.range.1.le
  have hb (s) (h : X ⊆ window s) := (endGas_plain room hc n (window_lev s)).single h hn
  refine ⟨?_,le_of_tendsto ht (hs.mono fun s h => (hb s h).2.1),
    le_of_tendsto (ht.sub_const 1).abs (hs.mono fun s h => (hb s h).2.2)⟩
  refine lt_of_lt_of_le (Real.exp_pos (-(X.card * (P.coeff*ε + 6*endCost P ε)))) (ge_of_tendsto ht ?_)
  filter_upwards [hs] with s h
  apply (Real.le_log_iff_exp_le (hb s h).1).mp
  exact (abs_le.mp ((endGas_plain room hc n (window_lev s)).log_bound h)).1

omit [NeZero P.L] in
theorem infinite_connected (hx : ∀ x ∈ X, x.lev = 0) (hy : ∀ x ∈ Y, x.lev = 0)
    (hd : Disjoint X Y) (hg : BlockGap X Y (d+1:ℝ)) :
    let r := rInfinite A g m n
    |r (X ∪ Y) - r X*r Y| ≤ 2^(X.card+Y.card) * (2/Real.log 2) * (6*endCost P ε/2^d) := by
  intro r
  have hu : ∀ x ∈ X ∪ Y, x.lev = 0 :=
    fun x h => (mem_union.mp h).elim (hx x) (hy x)
  refine le_of_tendsto ((window_limit room hc n hu).sub
    ((window_limit room hc n hx).mul (window_limit room hc n hy))).abs ?_
  filter_upwards [window_eventually hx,window_eventually hy] with s hs ht
  exact (endGas_plain room hc n (window_lev s)).connected hs ht hd
    (bridge_length P.odd.pos (window_lev s) hs ht hg)

end
end ConformalPhi4.Volume
