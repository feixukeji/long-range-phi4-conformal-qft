import ConformalPhi4.Volume.LimitJet
import ConformalPhi4.Volume.GapJet

/-! One choice of constant, uniform over trajectories, times and holes. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {d : ℝ} {X Y : Finset Blk}

def holeCost (P : Plan N) :=
  8 / Real.log 2 * (P.coeff + vConstant P + 6*bulkConstant P)

lemma holeCost_pos (P : Plan N) : 0 < holeCost P := by
  have := P.coeff_pos; have := vConstant_pos P; have := bulkConstant_pos P
  have := Real.log_pos (one_lt_two : (1:ℝ) < 2)
  unfold holeCost; positivity

lemma end_linear (A : D.Dynamics P ε) : endCost P ε ≤ bulkConstant P * ε := by
  apply mul_le_mul_of_nonneg_left _ (bulkConstant_pos P).le
  nlinarith [A.S.small.range.2,A.S.small.range.1]

lemma hole_linear (A : D.Dynamics P ε) :
    2 / Real.log 2 * (P.coeff*ε + 6*endCost P ε) ≤ holeCost P * ε ∧
    edgeCost P ε ≤ holeCost P * ε ∧ holeCost P * ε ≤ holeCost P := by
  have hl := Real.log_pos (one_lt_two : (1:ℝ) < 2)
  have hp := mul_pos P.coeff_pos A.S.small.range.1
  have hv := mul_pos (vConstant_pos P) A.S.small.range.1
  have hh := endCost_nonneg P ε
  refine ⟨?_,?_,mul_le_of_le_one_right (holeCost_pos _).le (by linarith [A.S.small.range.2])⟩
  · rw [holeCost,mul_assoc]
    exact mul_le_mul (by gcongr; norm_num) (by linarith [end_linear A]) (by positivity) (by positivity)
  rw [holeCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [end_linear A]) (by positivity)

lemma scalar_pair (room : JetRoom A) (hc : A.Critical g m) (n : ℕ)
    (hx : Limit.Layer X) (hy : Limit.Layer Y) (hd : Disjoint X Y) (hg : Limit.Gap X Y d) :
    ‖Limit.hole A g m n (X ∪ Y) - Limit.hole A g m n X * Limit.hole A g m n Y‖ ≤
      36*holeCost P * 2^(X.card+Y.card) * (2:ℝ)^(-d) := by
  have hu : Limit.Layer (X ∪ Y) := fun x h => (mem_union.mp h).elim (hx x) (hy x)
  have h := room.toTerminalRoom
  simp only [hole_eq h hc n hu,hole_eq h hc n hx,hole_eq h hc n hy,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine le_of_tendsto ((window_limit h hc n hu).sub
    ((window_limit h hc n hx).mul (window_limit h hc n hy))).abs ?_
  filter_upwards [window_eventually hx,window_eventually hy] with s hs ht
  let k := ⌊d⌋₊-1
  have hgap : Gap (Tch P.L) (window s) X Y k := by
    rcases weak_gap hg with hk | hk
    · intro Z _; exact (le_of_eq hk).trans (Nat.zero_le _)
    exact bridge_length P.odd.pos (window_lev _) hs ht hk
  refine ((endGas_plain h hc n (window_lev s)).connected hs ht hd hgap).trans ?_
  have hp := mul_pos P.coeff_pos A.S.small.range.1
  have hl := Real.log_pos (one_lt_two : (1:ℝ) < 2)
  have ht : 2 / Real.log 2 * (6*endCost P ε) ≤ 9 * holeCost P :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) (by positivity)).trans
      ((hole_linear A).1.trans ((hole_linear A).2.2.trans
        (le_mul_of_one_le_left (holeCost_pos P).le (by norm_num))))
  have hd' : 0 ≤ d := hg.elim (fun h => h.ge) And.left
  have hq := endCost_nonneg P ε
  have hh := holeCost_pos P
  rw [div_eq_mul_one_div (6 * _),mul_assoc,← mul_assoc (2/Real.log 2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul ht (weak_power hd') (by positivity)
    (by positivity)) (by positivity)).trans_eq ?_
  ring

end
end ConformalPhi4.Volume
