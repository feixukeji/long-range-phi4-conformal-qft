import ConformalPhi4.Volume.FitsStep
import ConformalPhi4.Volume.FitsSum
import ConformalPhi4.Volume.Series

/-! Thermodynamic limits of the full one-mark and two-mark recursions. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {k k' : Data A} {B B' : Finset Blk} {w w' : Sequence}
  {j : E3 → ℝ}

variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)
  (hc : A.Critical g m)
include room rt he hc

set_option maxHeartbeats 750000 in
theorem single_payoff (n l : ℕ) (hw : Fits A B w k) (hj : Located B j) :
    Tendsto (fun q => payoff₁ A g m q l n j (w (sideAt P.L q l))) atTop
      (𝓝 (Limit.terminal A g m (n+l) (propagate A g m n j k l))) := by
  induction l generalizing n B w k j with
  | zero => exact hw.single_sum rt hc n
  | succ l ih =>
    simp only [payoff₁_step,show n+(l+1)=n+1+l by omega,shifted_start]
    have H := ih (n+1) (hw.one room he hc n hj) (hj.next P.odd (scalingDimension ε))
    simp only [seqOne] at H
    exact H

set_option maxHeartbeats 900000 in
theorem pair_payoff (n l : ℕ) (hw : Fits A B w k) (hw' : Fits A B' w' k') (hj : Located B j) :
    Tendsto (fun q => payoff₂ A g m q l n j (w (sideAt P.L q l)) (w' (sideAt P.L q l)))
      atTop (𝓝 (series A g m n l j k k')) := by
  induction l generalizing n B B' w k w' k' j with
  | zero =>
    simp only [series,range_zero,sum_empty,add_zero]
    exact hw.pair_sum rt hc n hw'
  | succ l ih =>
    simp only [payoff₂,series_step]
    have H := hj.next P.odd (scalingDimension ε)
    have HT := (ih (n+1) (hw.one room he hc n hj) (hw'.one room he hc n (located_zero _)) H).add
      (single_payoff room rt he hc (n+1) l (hw.merged room he hc n hj hw') H)
    simp only [seqOne,seqMerge] at HT
    exact HT

omit room rt he hc in
lemma Fits.eventually_side (hw : Fits A B w k) (l : ℕ) :
    ∀ᶠ q in atTop, Controlled (2*P.κ) (w (sideAt P.L q l)) ∧ Carries (w (sideAt P.L q l)) B := by
  obtain ⟨_,hb⟩ := hw.bound
  have ht : Tendsto (fun q => sideAt P.L q l) atTop atTop := tendsto_atTop_mono
    (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos _ _)) tendsto_id
  filter_upwards [ht.eventually hb] with q hh using ⟨hh.1.controlled,hh.2⟩

theorem run_single_limit (n l : ℕ) (hw : Fits A B w k) (hj : Located B j) :
    Tendsto (fun q => run A q l (density₁ (sideAt P.L q l) A g m n j (w (sideAt P.L q l))) /
      run A q l (density₀ (sideAt P.L q l) A g m n)) atTop
      (𝓝 (Complex.exp ((quadratic j (band A l):ℂ)/2) *
        Limit.terminal A g m (n+l) (propagate A g m n j k l))) := by
  refine ((single_payoff room rt he hc n l hw hj).const_mul _).congr' ?_
  filter_upwards [gain_eventually A l hj.1,hw.eventually_side l,eventually_ge_atTop 26]
    with q hg hq hq'
  rw [run₁ rt hc (by omega) room.triple he l n hw.poly hj hq.1 hq.2,hg]

theorem run_pair_limit (n l : ℕ) (hw : Fits A B w k) (hw' : Fits A B' w' k') (hj : Located B j) :
    Tendsto (fun q => run A q l (density₂ (sideAt P.L q l) A g m n j
      (w (sideAt P.L q l)) (w' (sideAt P.L q l))) /
      run A q l (density₀ (sideAt P.L q l) A g m n)) atTop
      (𝓝 (Complex.exp ((quadratic j (band A l):ℂ)/2) * series A g m n l j k k')) := by
  refine ((pair_payoff room rt he hc n l hw hw' hj).const_mul _).congr' ?_
  filter_upwards [gain_eventually A l hj.1,hw.eventually_side l,hw'.eventually_side l,
    eventually_ge_atTop 26] with q hg hq hu hq'
  rw [run₂ rt hc (by omega) room.triple he l n hw.poly hw'.poly hj hq.1 hu.1 hq.2 hu.2,hg]

end
end ConformalPhi4.Volume
