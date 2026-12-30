import ConformalPhi4.Volume.ShiftCost

/-! Shift the unit, the propagated bare insertion, and their contact part. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {B C : Finset Blk} {w : Sequence} {k : Data A}
  {H : Sm} {v : Family A} {y : Blk}

structure BeforeShift (A : D.Dynamics P ε) (B : Finset Blk) (w : Sequence) (k : Data A) : Prop where
  poly : IsPoly P.L 0 B
  read : Readable A k
  valid : ValidOn A k
  bound : ∃ b, ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], NormBound A P.κ (w a) b ∧ Carries (w a) B
  localEq : Agrees A w k

omit [NeZero P.L] in
theorem BeforeShift.shift (hw : BeforeShift A B w k) (h : Confined C H) (hC : Level C) :
    Fits A B (shifted h.compact w) (Limit.move A H k) :=
  fits_shift hw.poly hw.read hw.valid hw.localEq h hC hw.bound

omit [NeZero P.L] in
theorem BeforeShift.fits (hw : BeforeShift A B w k) : Fits A B w k := by
  obtain ⟨b,hb⟩ := hw.bound
  refine ⟨hw.poly,hw.read,fun X h => by simpa only [evalData,map_zero] using hw.valid X h 0,
    ⟨b,?_⟩,hw.localEq⟩
  filter_upwards [hb] with _ hh _ using ⟨hh.1.double,hh.2⟩

theorem unit_before (room : Room A) (hc : A.Critical g m) (n : ℕ) (hb : IsPoly P.L 0 B) :
    BeforeShift A B (unitSeed A g m n B) (Limit.unitMark A g m n B) := by
  refine ⟨hb,readable_unit hc n B,valid_unit hc n hb.2,
    ⟨unitPrice ((P.L:ℝ)^5) (1/54) B.card,?_⟩,unit_agrees hc n hb.2⟩
  filter_upwards [eventually_ge_atTop 29] with a ha _ using
    ⟨unit_norm room ha hc n hb,unit_carries A g m n B⟩

theorem join_before (room : Room A) (hc : A.Critical g m) (n : ℕ) (hb : IsPoly P.L 0 B)
    (hw : BeforeShift A C w k) :
    BeforeShift A B (joinSeed A g m n B w) (Limit.contact A g m n B k) := by
  obtain ⟨b,h⟩ := hw.bound
  obtain ⟨x,hx⟩ := hw.poly.1.1
  refine ⟨hb,readable_join hc n B hw.read,valid_join hc n hb.2 hw.valid,
    ⟨b*unitPrice ((P.L:ℝ)^5) (1/54) B.card,?_⟩,join_agrees hc n hb.2 hw.localEq⟩
  filter_upwards [h,eventually_ge_atTop 29] with a hh ha _ using
    ⟨join_norm room ha hc n hb hh.1 (hh.2 x hx),join_carries A g m n B w⟩

lemma sourceAt_zero (L : ℕ) (Δ : ℝ) (i : ℕ) : sourceAt L Δ 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sourceAt_succ,ih]; ext; simp [nextSource]

theorem bare_before (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    (hv : Input A P.κ B v) (hy : y ∈ B) (n : ℕ) :
    BeforeShift A (regionAt P.L B n)
      (march A g m 0 0 (fun a => initialMark a A (values v) y) n)
      (propagate A g m 0 0 (values v) n) := by
  induction n with
  | zero =>
    refine ⟨hv.1,readable_regular hv.2.1.2.2,fun X hx _ => hv.2.1.1 X (fun hh => hx hh.2) _,
      ⟨(large A 0 0 P.κ (values v)).toReal,?_⟩,agrees_anchor (hv.1.2 _ hy) ?_⟩
    · exact Eventually.of_forall fun a _ => ⟨initialMark_norm a hv hy,Carries.initial hv y⟩
    filter_upwards [eventually_ge_atTop 3] with a ha _ using initialMark_eq ha hv hy
  | succ n ih =>
    let w : Sequence := march A g m 0 0 (fun a => initialMark a A (values v) y) n
    have hh := ih.fits.one room he hc (0+n) (located_zero _)
    rw [regionAt_succ,propagate,sourceAt_zero]
    have heq : march A g m 0 0 (fun a => initialMark a A (values v) y) (n+1) =
        seqOne A g m (0+n) 0 w := by
      funext a _
      rw [march,sourceAt_zero]; rfl
    rw [heq]
    obtain ⟨b,hb⟩ := ih.fits.next_bound
    obtain ⟨x,hx⟩ := ih.poly.1.1
    refine ⟨hh.poly,hh.read,fun X hn _ => relabelRemainder_supported _ X (fun h => hn h.2) _,
      ⟨markBound P (markScale A 0) b 0,?_⟩,hh.localEq⟩
    filter_upwards [hb,eventually_ge_atTop 29] with a h ha _
    have hj := located_zero (regionAt P.L B n)
    exact ⟨torusOne_bound room ha he hc (0+n) hj.1 (h.2.source P.odd hj) h.1 (h.2 x hx),
      h.2.one _ _ _ _ _⟩

end
end ConformalPhi4.Volume
