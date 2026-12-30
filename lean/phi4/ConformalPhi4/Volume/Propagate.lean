import ConformalPhi4.Volume.SourceFlow

/-! A fixed sequence of coefficients in the infinite lattice comparison.
No representative is selected between iterations of the function itself. -/
open Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m c C R : ℝ} {k : Family A} {j : E3 → ℝ}
  {B : Finset Blk} {L : ℕ}

def sourceAt (L : ℕ) (Δ : ℝ) (j : E3 → ℝ) (i : ℕ) := (nextSource L Δ)^[i] j
def regionAt (L : ℕ) (B : Finset Blk) (i : ℕ) := (nextRegion L)^[i] B

lemma sourceAt_succ (L : ℕ) (Δ : ℝ) (j : E3 → ℝ) (i : ℕ) :
    sourceAt L Δ j (i+1) = nextSource L Δ (sourceAt L Δ j i) :=
  Function.iterate_succ_apply' ..

lemma regionAt_succ (L : ℕ) (B : Finset Blk) (i : ℕ) :
    regionAt L B (i+1) = nextRegion L (regionAt L B i) := Function.iterate_succ_apply' ..

lemma sourceAt_mass (hL : 1 ≤ L) (Δ : ℝ) (j : E3 → ℝ) (i : ℕ) :
    mass (sourceAt L Δ j i) = ((L:ℝ)^(-Δ))^i * mass j := by
  induction i with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ i ih =>
    rw [sourceAt_succ,scale_mass (by exact_mod_cast hL : 0 < (L:ℝ)),ih,pow_succ',mul_assoc]

theorem Located.iterate (h : Located B j) (ho : Odd L) (Δ : ℝ) (i : ℕ) :
    Located (regionAt L B i) (sourceAt L Δ j i) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [regionAt_succ,sourceAt_succ]; exact ih.next ho Δ

def propagate (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (w : Data A) :
    ℕ → Data A
  | 0 => w
  | i+1 => relabelRemainder P.L 0 1
      (oneMark A g m (n+i) (sourceAt P.L (scalingDimension ε) j i) (propagate A g m n j w i))

theorem propagate_input (src : SourceEstimate D P ε R C) (sh : ShiftEstimate D P ε c)
    (hc : A.Critical g m) (n : ℕ) (hk : Input A (2*P.κ) B k) (hj : Located B j)
    (ht : mass j ≤ R) (i : ℕ) :
    ∃ u : Family A, values u = propagate A g m n j (values k) i ∧
      Input A (if i = 0 then 2*P.κ else P.κ) (regionAt P.L B i) u := by
  have hm : 0 ≤ mass j := MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)
  have hR := hm.trans ht
  have hd : 0 ≤ scalingDimension ε := by
    unfold scalingDimension; linarith [A.S.small.range.2]
  induction i with
  | zero => exact ⟨k,rfl,by simpa [regionAt] using hk⟩
  | succ i ih =>
    obtain ⟨v,hv,h⟩ := ih
    have hv' : Input A (2*P.κ) (regionAt P.L B i) v := by
      split_ifs at h
      · exact h
      · exact h.enlarged
    have ht' : mass (sourceAt P.L (scalingDimension ε) j i) ≤ R := by
      rw [sourceAt_mass P.odd.pos]
      exact (mul_le_of_le_one_left hm (pow_le_one₀ (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos P.L1.le (neg_nonpos.mpr hd)))).trans ht
    obtain ⟨u,hu,he⟩ := sourced_next src sh hc hR (n+i) hv' (hj.iterate P.odd _ i) ht'
    rw [propagate,regionAt_succ,if_neg (Nat.succ_ne_zero i),← hv]
    exact ⟨u,he,hu⟩

/-- The small ε threshold works for all source radii and all starting depths. -/
theorem MarkInput.iteration {K : ℝ} (H : MarkInput D P K) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P e) (g m : ℝ), A.Critical g m →
      ∀ (n : ℕ) (B : Finset Blk) (k : Family A) (j : E3 → ℝ),
      Input A (2*P.κ) B k → Located B j → ∀ i : ℕ,
        ∃ u : Family A, values u = propagate A g m n j (values k) i ∧
          Input A (if i = 0 then 2*P.κ else P.κ) (regionAt P.L B i) u := by
  obtain ⟨F,hF⟩ := H.source
  obtain ⟨C,_,hC⟩ := H.shift
  filter_upwards [hF,hC] with e he hs
  intro A g m hc n B k j hk hj i
  exact propagate_input (he (mass j) (MeasureTheory.integral_nonneg (fun _ => abs_nonneg _))).2
    hs hc n hk hj le_rfl i

end
end ConformalPhi4.Volume
