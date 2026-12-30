import ConformalPhi4.Volume.Fits

/-! Propagate local agreement through one shell, with all collision terms. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {k k' : Data A} {j : E3 → ℝ} {B B' : Finset Blk} {w w' : Sequence}
open Cluster
local instance (priority := high) fitsStepEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

lemma agrees_step (hj : Ward1.BC j) (hw : Agrees A w k) (hw' : Agrees A w' k')
    (t : Sequence) (v : Data A)
    (ht : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], Supported (t a))
    (hs : ∀ (a r : ℕ) [NeZero a], 29 ≤ a → Lift (chart a r) (unchart a r) →
      Inside j (liftedRegion P.L (chart a r) (unchart a r)) →
      Matches A (w (a*P.L)) k (chart a r) (unchart a r) →
      Matches A (w' (a*P.L)) k' (chart a r) (unchart a r) →
      ∀ Y ⊆ chart a r, Conn Adj Y → ∀ φ ∈ periodicSet a,
        t a Y φ = evalData A (relabelRemainder P.L 0 1 v) (Y.image (block 0 ∘ unchart a r)) φ) :
    Agrees A t (relabelRemainder P.L 0 1 v) := by
  intro X hx
  obtain ⟨R,hR⟩ := hj.supp
  obtain ⟨s,hs'⟩ := exists_nat_gt (R+1)
  obtain ⟨r,hr,hx'⟩ := ((eventually_ge_atTop s).and (window_eventually hx)).exists
  have hbound (x) (hn : j x ≠ 0) : ‖x‖ + 1 ≤ r := by
    have hh : ‖x‖ ≤ R := le_of_not_gt fun h => hn (hR x h)
    exact (by linarith : ‖x‖ + 1 ≤ s).trans (by exact_mod_cast hr)
  filter_upwards [eventually_ge_atTop 29,eventually_ge_atTop (2*r+2),ht,hw.inChart r,hw'.inChart r]
    with a ha ha' hh hm hm' _ φ hp
  have h := chart_lift ha'
  have hy := chart_contains a hx'
  have he := chart_section ha' hx'
  by_cases hc : Conn Adj (project a X)
  · exact (hs a r ha h (chart_inside ha' P.odd.pos hbound) hm hm' _ hy hc φ hp).trans (by rw [he])
  have hn := (h.mono hy).not_poly hc P.odd.pos
  rw [he] at hn
  rw [hh _ hc,evalData,relabelRemainder_supported _ _ hn]
  rfl

def seqOne (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (w : Sequence) :
    Sequence := fun a _ => torusOne a A g m n j (w (a*P.L))

def seqMerge (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (w w' : Sequence) :
    Sequence := fun a _ => torusMerge a A g m n j (w (a*P.L)) (w' (a*P.L))

lemma Fits.next_bound (hw : Fits A B w k) :
    ∃ b, ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], NormBound A (2*P.κ) (w (a*P.L)) b ∧
      Carries (w (a*P.L)) B := by
  obtain ⟨b,hb⟩ := hw.bound
  have ht : Tendsto (fun a : ℕ => a*P.L) atTop atTop := tendsto_atTop_mono
    (fun a => Nat.le_mul_of_pos_right a P.odd.pos) tendsto_id
  refine ⟨b,?_⟩
  filter_upwards [ht.eventually hb] with a hh _ using hh

variable (hw : Fits A B w k) (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
  (n : ℕ) (hj : Located B j)
include hw room he hc hj

theorem Fits.one :
    Fits A (nextRegion P.L B) (seqOne A g m n j w)
      (relabelRemainder P.L 0 1 (oneMark A g m n j k)) := by
  obtain ⟨b,hb⟩ := hw.next_bound
  obtain ⟨x,hx⟩ := hw.poly.1.1
  have ht : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
      NormBound A (2*P.κ) (seqOne A g m n j w a) (markBound P (markScale A j) b 0) ∧
      Carries (seqOne A g m n j w a) (nextRegion P.L B) := by
    filter_upwards [hb,eventually_ge_atTop 29] with a hh ha _
    exact ⟨(torusOne_bound room ha he hc n hj.1 (hh.2.source P.odd hj) hh.1 (hh.2 _ hx)).double,
      hh.2.one _ _ _ _ _⟩
  refine ⟨next_poly (P := P) P.odd hw.poly,hw.read.one hc n hj.1,fun X hn =>
    relabelRemainder_supported _ X (fun h => hn h.2) _,⟨_,ht⟩,
    agrees_step hj.1 hw.localEq hw.localEq _ _ ?_ ?_⟩
  · filter_upwards [ht] with a hh _ using hh.1.2.1
  intro a r _ ha hl hs hm _ Y hy hY φ hp
  exact hl.subOne hy hY ha hc n hp hj.1 hs hm hw.read

theorem Fits.merged (hw' : Fits A B' w' k') :
    Fits A (nextRegion P.L B) (seqMerge A g m n j w w')
      (relabelRemainder P.L 0 1 (merge A g m n j k k')) := by
  obtain ⟨b,hb⟩ := hw.next_bound
  obtain ⟨c,hc'⟩ := hw'.next_bound
  obtain ⟨x,hx⟩ := hw.poly.1.1
  obtain ⟨y,hy⟩ := hw'.poly.1.1
  have ht : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
      NormBound A (2*P.κ) (seqMerge A g m n j w w' a) (markBound P (markScale A j) b c) ∧
      Carries (seqMerge A g m n j w w' a) (nextRegion P.L B) := by
    filter_upwards [hb,hc',eventually_ge_atTop 29] with a hh hh' ha _
    exact ⟨(marked_bounds room ha he hc n hj.1 (hh.2.source P.odd hj) hh.1 hh'.1 (hh.2 _ hx)
        (hh'.2 _ hy)).2.double,hh.2.merged (hh'.2 _ hy) _ _ _ _ _⟩
  refine ⟨next_poly (P := P) P.odd hw.poly,hw.read.merged hw'.read hc n hj.1,fun X hn =>
    relabelRemainder_supported _ X (fun h => hn h.2) _,⟨_,ht⟩,
    agrees_step hj.1 hw.localEq hw'.localEq _ _ ?_ ?_⟩
  · filter_upwards [ht] with a hh _ using hh.1.2.1
  intro a r _ ha hl hs hm hm' Y hy hY φ hp
  exact hl.subMerge hy hY ha hc n hp hj.1 hs hm hw.read hm' hw'.read

end
end ConformalPhi4.Volume
