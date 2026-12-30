import ConformalPhi4.Volume.Fits

/-! The terminal sums with the order, holes and index sets of Limit.Input. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {k k' : Data A} {B B' : Finset Blk} {w w' : Sequence}
open Polymer
variable (hw : Fits A B w k) (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ)
include hw room hc

theorem Fits.single_sum :
    Tendsto (fun q : ℕ => markRatio (q+3) A g m n (w (q+3))) atTop
      (𝓝 (Limit.terminal A g m n k)) := by
  obtain ⟨_,_,hb,hv⟩ := hw.limit
  suffices endSingle A g m n (fun X => k X 0) = Limit.terminal A g m n k by
    rw [← this]; exact (terminal_single_sum room hc n hb hv).2
  unfold endSingle Limit.terminal
  refine tsum_congr fun X => ?_
  by_cases hx : Level X
  · rw [hole_eq room hc n hx]
  simp [hw.valid X hx]

theorem Fits.pair_sum (hw' : Fits A B' w' k') :
    Tendsto (fun q : ℕ => pairRatio (q+3) A g m n (w (q+3)) (w' (q+3))) atTop
      (𝓝 (Limit.separate A g m n k k')) := by
  obtain ⟨_,_,hb,hv⟩ := hw.limit
  obtain ⟨_,_,hb',hv'⟩ := hw'.limit
  obtain ⟨hs,ht⟩ := terminal_pair_sum room hc n hb hv hb' hv'
  suffices endPair A g m n (fun X => k X 0) (fun Y => k' Y 0) = Limit.separate A g m n k k' by
    rw [← this]; exact ht
  rw [endPair,hs.tsum_prod,Limit.separate]
  refine tsum_congr fun Y => tsum_congr fun X => ?_
  simp only [separated]
  split
  · by_cases hx : Level X
    · by_cases hy : Level Y
      · rw [hole_eq room hc n (X := Y ∪ X) (fun z hz => (mem_union.mp hz).elim (hy z) (hx z)),
          mul_assoc]
      simp [hw'.valid Y hy]
    simp [hw.valid X hx]
  rfl

end
end ConformalPhi4.Volume
