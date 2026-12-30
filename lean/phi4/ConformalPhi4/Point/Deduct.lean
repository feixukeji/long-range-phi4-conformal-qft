import ConformalPhi4.Point.JoinRead

/-! 一次同时扣去有限族活动度，同时记录无限格和周期格上的等式。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Point.Labels Dynamics Polymer Extraction Ins
set_option maxHeartbeats 2200000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i : ι} {y : Blk} {B : Finset Blk}
  {w : Sequence} {u : ι → Sequence}
  {α : Type} {t : Finset α}

variable {k : Data A}

omit [NeZero P.L] in
lemma BeforeShift.root (hy : y ∈ B) (hw : BeforeShift A B w k) :
    BeforeShift A {y} w k := by
  obtain ⟨b,hb⟩ := hw.bound
  refine ⟨Wick.single_poly _ (hw.poly.2 y hy),hw.read,hw.valid,⟨b,?_⟩,hw.localEq⟩
  filter_upwards [hb] with a ha _ using
    ⟨ha.1,fun _ h => ha.2 _ (singleton_subset_iff.mpr hy h)⟩

omit [NeZero P.L] in
lemma BeforeShift.minus {v : Sequence} {z : Data A} (hw : BeforeShift A B w k)
    (hv : BeforeShift A B v z) : BeforeShift A B (blendSeq w v (-1)) (k-z) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hw.blend hv (-1)

omit [NeZero P.L] in
lemma BeforeShift.deduct (hw : BeforeShift A B w k)
    (c : α → ℝ) (f : α → Sequence) (b : α → Data A)
    (hf : ∀ j ∈ t, BeforeShift A B (f j) (b j)) :
    ∃ v : Sequence, BeforeShift A B v (k - ∑ j ∈ t, c j • b j) ∧
      ∀ a, ∀ [NeZero a], ∀ φ, atField (w a) φ =
        atField (v a) φ + ∑ j ∈ t, (c j:ℂ) • atField (f j a) φ := by
  induction t using Finset.induction_on with
  | empty => exact ⟨w,by rw [sum_empty,sub_zero]; exact hw,by simp⟩
  | @insert j t hj ih =>
    obtain ⟨v,hv,he⟩ := ih (fun l hl => hf _ (mem_insert_of_mem hl))
    have h := hv.blend (hf j (mem_insert_self ..)) (-c j)
    refine ⟨blendSeq v (f j) (-c j),?_,?_⟩
    · rw [sum_insert hj,add_comm (c j • _),← sub_sub,sub_eq_add_neg _ (c j • _)]
      rw [neg_smul] at h
      exact h
    intro a _ φ
    rw [he,sum_insert hj]
    funext X
    simp only [Pi.add_apply,atField,blendSeq,blendMark,Pi.smul_apply,smul_eq_mul,
      Complex.ofReal_neg,neg_mul]
    abel

variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    (hu : ∀ j ∈ s, Admitted A (u j))

include room rt he hc hu in
lemma pinned_split (n l : ℕ) (hi : i ∉ s) (c : α → ℂ) (f : α → Sequence)
    {v : Sequence} (hw : Admitted A w) (hv : Admitted A v) (hf : ∀ j ∈ t, Admitted A (f j))
    (h : ∀ a, ∀ [NeZero a], ∀ φ, atField (w a) φ =
      atField (v a) φ + ∑ j ∈ t, c j • atField (f j a) φ) :
    pinned A g m n l i s u w = pinned A g m n l i s u v +
      ∑ j ∈ t, c j * pinned A g m n l i s u (f j) := by
  let b : Option α → ℂ := fun j => Option.elim j 1 c
  let r : Option α → Sequence := fun j => Option.elim j v f
  have hr : ∀ j ∈ t.insertNone, Admitted A (r j) := by
    rintro (_|j) hj
    · exact hv
    exact hf _ (by simpa using hj)
  have hs := pinned_sum room rt he hc hu n l hi _ b r hr hw (by
    filter_upwards with a _ φ
    rw [sum_insertNone]
    simpa only [b,r,Option.elim_none,Option.elim_some,one_smul] using h a φ)
  rw [sum_insertNone] at hs
  simpa only [b,r,Option.elim_none,Option.elim_some,one_mul] using hs

include room rt he hc hu in
lemma pinned_blend (n l : ℕ) (hi : i ∉ s) {v : Sequence} {c : ℝ}
    (hw : Admitted A w) (hv : Admitted A v) (hb : Admitted A (blendSeq w v c)) :
    pinned A g m n l i s u (blendSeq w v c) = pinned A g m n l i s u w +
      (c:ℂ) * pinned A g m n l i s u v := by
  have hh := pinned_split room rt he hc hu n l hi (t := {()})
    (fun _ => (c:ℂ)) (fun _ => v) hb hw (fun _ _ => hv) (by
      intro a _ φ
      rw [sum_singleton]; rfl)
  rwa [sum_singleton] at hh

end
end ConformalPhi4.Volume
