import ConformalPhi4.Volume.TerminalCost

/-! The complete terminal interface for autonomous critical trajectories. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε}

theorem terminal_interface (room : JetRoom A) (hc : A.Critical g m) (n : ℕ) :
    Limit.Terminal A g m (36*holeCost P) n := by
  have h := room.toTerminalRoom
  have hp := holeCost_pos P
  have he := A.S.small.range.1
  have hn := edge_nonneg A
  refine ⟨fun X hx => ?_,fun X hx => ?_,fun X hx => ?_,fun X Y hx hy hd d hg =>
    scalar_pair room hc n hx hy hd hg,?_,?_⟩
  · rw [hole_eq h hc n hx]; exact box_limit h hc n hx
  · rw [hole_eq h hc n hx,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (infinite_bounds h hc n hx).1]
    exact (infinite_bounds h hc n hx).2.1
  · rw [hole_eq h hc n hx,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    refine (infinite_bounds h hc n hx).2.2.trans ?_
    rw [mul_assoc,mul_comm _ ((2:ℝ)^X.card),mul_assoc (36:ℝ)]
    exact mul_le_mul_of_nonneg_left ((hole_linear A).1.trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (by positivity)
  · intro X R hx hr _ d hg
    rw [show 36*holeCost P*ε*2^X.card*2^(-d) =
      3 * (12*holeCost P*ε*2^X.card*2^(-d)) by ring]
    refine jetBound_of_tail (fun r => box_smooth h hc n r X) (by positivity) fun f hf =>
      ⟨_,box_jet_limit room hc n hx hf,(single_edge room hc n hf hx hr (weak_gap hg)).trans ?_⟩
    have hw := weak_power (d := d) (hg.elim (fun h => h.ge) And.left)
    have ht := (hole_linear A).2.1.trans (le_mul_of_one_le_left (by positivity)
      (by norm_num : (1:ℝ) ≤ 3))
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2^X.card))
      hw (by positivity) (by positivity)).trans_eq ?_
    ring
  intro X Y R hx hy hd hr _ d hg
  rw [show 36*holeCost P*2^(X.card+Y.card)*2^(-d) =
    3 * (12*holeCost P*2^(X.card+Y.card)*2^(-d)) by ring]
  have hs (r) : PlaneSmooth (Limit.connected A g m n X Y r) :=
    fun u v => (box_smooth h hc n r (X ∪ Y) u v).sub
      ((box_smooth h hc n r X u v).mul (box_smooth h hc n r Y u v))
  refine jetBound_of_tail hs (by positivity) fun f hf => ⟨_,pair_jet_limit room hc n hx hy hf,?_⟩
  have hd' : 0 ≤ d := hg.elim (fun h => h.elim (fun h => h.ge) And.left)
    (fun h => h.elim (fun h => h.ge) And.left)
  have hb := two_edge room hc n hf hx hy hd hr (hg.imp weak_gap weak_gap)
  have hw := weak_power hd'
  have ht := (hole_linear A).2.1.trans (hole_linear A).2.2
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (mul_le_mul ht hw (by positivity)
    hp.le) (by positivity : (0:ℝ) ≤ 3*2^(X.card+Y.card))).trans_eq (by ring))
  rcases hb with hb | hb
  · exact (tail_le _).trans (hb.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity)))
  exact hb

theorem terminal_family (h : Boosted P 27) (D : DCutoff) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ),
      A.Critical g μ → ∀ i, Limit.Terminal A g μ C i := by
  refine ⟨36*holeCost P,mul_pos (by norm_num) (holeCost_pos P),?_⟩
  filter_upwards [jet_eventually h D] with _ he A _ _ hc i using terminal_interface (he A) hc i

end
end ConformalPhi4.Volume
