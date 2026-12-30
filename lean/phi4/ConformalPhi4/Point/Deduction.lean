import ConformalPhi4.Point.Deduct

/-! 一次投影的两种扣除项。对合并根扣单位，对单点扣收集前后的一次场之差。 -/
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

open Dynamics.Frame EndPoint Initial
variable {n : ℕ} {a : ℝ} {p : Packet A}

inductive Debit (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk)
    (a : ℝ) (w : Sequence) (scalar : Prop) : Prop where
  | unit (ok : scalar) (B : Finset Blk) (poly : IsPoly P.L 0 B) (small : B.card ≤ 8) (loc : y ∈ B)
      (eq : w = unitSeed A g m n B)
  | field (B : Finset Blk) (poly : IsPoly P.L 0 B) (small : B.card ≤ 8) (loc : y ∈ B)
      (z : Packet A) (site : z.site = y) (real : z.IsReal) (cost : Spare z.value a)
      (eq : w = blendSeq (joinSeed A g m n B z.seq) z.seq (-1))

/-- The identity is kept before applying the normalized functional. -/
def Deduction (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk)
    (a b : ℝ) (w v : Sequence) (scalar : Prop) :=
  ∃ (S : Finset (Finset Blk)) (c : Finset Blk → ℝ) (f : Finset Blk → Sequence),
    (∑ X ∈ S, |c X|) ≤ b ∧
    (∀ X ∈ S, Debit A g m n y a (f X) scalar) ∧
    (∀ r, ∀ [NeZero r], ∀ φ, atField (w r) φ =
      atField (v r) φ + ∑ X ∈ S, (c X:ℂ) • atField (f X r) φ)

variable {scalar : Prop}

lemma Deduction.same (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (a : ℝ)
    (w : Sequence) : Deduction A g m n y a 0 w w scalar :=
  ⟨∅,0,fun _ => w,by simp,by simp,by simp⟩

lemma Deduction.mono {v : Sequence} {b c r : ℝ} (h : Deduction A g m n y a b w v scalar)
    (ha : a ≤ c) (hb : b ≤ r) : Deduction A g m n y c r w v scalar := by
  obtain ⟨S,d,f,hs,hf,he⟩ := h
  refine ⟨S,d,f,hs.trans hb,fun X hx => ?_,he⟩
  cases hf X hx with
  | unit ok B h l m e => exact .unit ok B h l m e
  | field B h l m z s hz c e => exact .field B h l m z s hz (c.mono ha) e

variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    (hu : ∀ j ∈ s, Admitted A (u j))
include room hc in
lemma Debit.admitted (d : Debit A g m n y a w scalar) : Admitted A w := by
  cases d with
  | unit _ B h _ _ e => rw [e]; exact (unit_before room.toRoom hc n h).admitted
  | field B h _ _ z _ _ _ e =>
    rw [e]
    exact ((join_other room hc n h z.before).minus z.before).admitted

include room rt he hc hu in
lemma Deduction.read {v : Sequence} {b : ℝ}
    (h : Deduction A g m n y a b w v scalar) (hw : Admitted A w) (hv : Admitted A v)
    (hi : i ∉ s) (l : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (test : ∀ z, Debit A g m n y a z scalar → ‖pinned A g m n l i s u z‖ ≤ R) :
    ‖pinned A g m n l i s u w - pinned A g m n l i s u v‖ ≤ b * R := by
  obtain ⟨S,d,f,hs,hf,h⟩ := h
  rw [pinned_split room rt he hc hu n l hi (fun X => (d X:ℂ)) f hw hv
    (fun X hx => (hf X hx).admitted room hc) h,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs hR))
  rw [sum_mul]
  refine sum_le_sum fun X hx => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (test _ (hf X hx)) (abs_nonneg _)

include room rt he hc hu in
lemma readMany_field (n l : ℕ) (hi : i ∉ s) (hB : IsPoly P.L 0 B) (hy : p.site ∈ B) :
    pinned A g m n l i s u (blendSeq (joinSeed A g m n B p.seq) p.seq (-1)) =
      -(∑ t ∈ groups s, absorbed A g m n l B i s (Function.update u i p.seq) {i} t) := by
  let f := Function.update u i p.seq
  have hf (j) (hj : j ∈ s) : f j = u j := Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) ..
  have hp : BeforeShift A {p.site} (f i) p.value.val := by
    rw [show f i = p.seq from Function.update_self ..]; exact p.before
  have h := readMany_join room rt he hc (fun j hj => (hf j hj).symm ▸ hu j hj) n l hi hB hy hp
  rw [pinned_on A g m n l hf i, show f i = p.seq from Function.update_self ..] at h
  have h₁ := join_other room hc n hB p.before
  rw [pinned_blend room rt he hc hu n l hi h₁.admitted p.before.admitted
    (h₁.minus p.before).admitted,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
  change pinned _ _ _ _ _ _ _ _ _ + -readMany A g m n l (insert i s) f = _
  rw [h]
  abel

end
end ConformalPhi4.Volume
