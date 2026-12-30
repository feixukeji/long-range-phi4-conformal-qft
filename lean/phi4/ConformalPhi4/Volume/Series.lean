import ConformalPhi4.Volume.LimitInput

/-! The infinite-volume expansion, separating the first collision. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε}

lemma source_start (L : ℕ) (Δ : ℝ) (j : E3 → ℝ) (i : ℕ) :
    sourceAt L Δ j (i+1) = sourceAt L Δ (nextSource L Δ j) i :=
  Function.iterate_succ_apply ..

lemma shifted_start (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (k : Data A) (i : ℕ) :
    propagate A g m n j k (i+1) =
      propagate A g m (n+1) (nextSource P.L (scalingDimension ε) j)
        (relabelRemainder P.L 0 1 (oneMark A g m n j k)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [propagate,ih,source_start,show n+(i+1)=n+1+i by omega]
    rfl

lemma zero_start (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (k : Data A) (i : ℕ) :
    propagate A g m n 0 k (i+1) =
      propagate A g m (n+1) 0 (relabelRemainder P.L 0 1 (oneMark A g m n 0 k)) i := by
  rw [shifted_start,show nextSource P.L (scalingDimension ε) 0 = 0 by ext; simp [nextSource]]

def collision (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (k k' : Data A) (i : ℕ) :=
  relabelRemainder P.L 0 1 (merge A g m (n+i) (sourceAt P.L (scalingDimension ε) j i)
    (propagate A g m n j k i) (propagate A g m n 0 k' i))

def series (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (j : E3 → ℝ) (k k' : Data A) :=
  Limit.separate A g m (n+l) (propagate A g m n j k l) (propagate A g m n 0 k' l) +
    ∑ i ∈ range l, Limit.terminal A g m (n+l)
      (propagate A g m (n+i+1) (sourceAt P.L (scalingDimension ε) j (i+1))
        (collision A g m n j k k' i) (l-i-1))

theorem series_step (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (j : E3 → ℝ) (k k' : Data A) :
    let s := nextSource P.L (scalingDimension ε) j
    series A g m n (l+1) j k k' =
      series A g m (n+1) l s (relabelRemainder P.L 0 1 (oneMark A g m n j k))
        (relabelRemainder P.L 0 1 (oneMark A g m n 0 k')) +
      Limit.terminal A g m (n+1+l)
        (propagate A g m (n+1) s (relabelRemainder P.L 0 1 (merge A g m n j k k')) l) := by
  intro s
  rw [series,series,sum_range_succ',← add_assoc,show n+(l+1)=n+1+l by omega,
    shifted_start,zero_start,Nat.sub_zero,Nat.add_sub_cancel]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)) rfl
  rw [collision,collision,source_start _ _ j (i+1),source_start _ _ j i,shifted_start A g m n j,
    zero_start A g m n,show n+(i+1)=n+1+i by omega,show l+1-(i+1)=l-i by omega]

end
end ConformalPhi4.Volume
