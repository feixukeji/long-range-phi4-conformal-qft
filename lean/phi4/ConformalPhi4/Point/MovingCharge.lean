import ConformalPhi4.Point.PacketContract

/-! 单点校正系数的逐项价格及带权余量。 -/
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
open Dynamics.Frame EndPoint Initial FSp
variable {n : ℕ} {a b C H : ℝ} {p : Packet A} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}
  (G : F.Context U) (room : MarkRoom A) (he : P.A*ε ≤ P.cL)

variable {z : E3} {e : LinearSite A g m n y z}
  {e' : LinearSite A g m (n+1) (parentMark P.L y) ((P.L:ℝ)⁻¹ • z)}
  {v : MovingState e} {v' : MovingState e'}
local notation "W" => wickPrice P ε Wick.Power.linear
local notation "δ" => (Volume.unitCost P 1 * W + W)

omit [NeZero P.L] in
lemma linear_spare (F : Dynamics.Frame A g m C H) (e : LinearSite A g m n y z) :
    Spare e.mark W := by
  obtain ⟨u,h,_,hs⟩ := F.wick_spare e.lev e.inside .linear n
  rw [show e.mark = u.val from Subtype.ext (e.value.trans h.symm)]
  exact hs

omit [NeZero P.L] in
lemma field_difference {k l : Data A} (hk : ActivityBall A 0 1 P.κ k a)
    (hl : ActivityBall A 0 1 P.κ l b) :
    ActivityBall A 0 1 P.κ (k-l) (a+b) := by
  simpa only [neg_one_smul,norm_neg,norm_one,one_mul,sub_eq_add_neg]
    using hk.add (hl.smul (-1))

omit [NeZero P.L] in
lemma field_multiple {k : Data A} (hk : ActivityBall A 0 1 P.κ k a) (c : ℝ) :
    ActivityBall A 0 1 P.κ (c • k) (|c| * a) := by
  have eq : (c:ℂ) • k = c • k := by
    funext X φ
    simp [Complex.real_smul]
  have h := hk.smul (c:ℂ)
  rwa [eq,Complex.norm_real,Real.norm_eq_abs] at h

omit [NeZero P.L] in
include G in
lemma field_charge (e : LinearSite A g m n y z) (hB : IsPoly P.L 0 B) (hs : B.card ≤ 8) :
    ActivityBall A 0 1 P.κ (contact A g m n B e.mark.val - e.mark.val) δ := by
  have hw := linear_spare F e
  have hh := contacts_price (s := {()}) (b := fun _ : Unit => y) (a := fun _ => W)
    (fun _ => e.mark) G n hB hs zero_le_one le_rfl (fun _ _ => hw.2)
    (fun _ _ => wickPrice_pos A .linear)
  rw [contacts_single _ _ _ _ _ _ () (Anchored.spec e.mark).anchor,card_singleton,prod_singleton] at hh
  exact field_difference hh ⟨hw.1,(Anchored.spec _).support,(Anchored.spec _).regular,hw.2⟩

omit [NeZero P.L] in
include G in
lemma moving_charge (h : v.Step v' C H) :
    Spare v'.value (2*C*Anchored.size v.value +
       (∑ X ∈ Flow.sm P.L y, |v.coeff X|) * δ) := by
  obtain ⟨_,_,ops⟩ := G.ops
  obtain ⟨E,_⟩ := ops.maps n y
  have ht := E.free_formula F.critical v.value
  rw [show Projection.toFineLayer P.L (oneMark A g m n 0 v.value.val) =
    Frame.advance A g m n 0 v.value.val from rfl,h.exact_step] at ht
  have hd : ActivityBall A 0 1 P.κ (v.adjustment e')
      ((∑ X ∈ Flow.sm P.L y, |v.coeff X|)*δ) := by
    rw [MovingState.adjustment,sum_mul]
    refine ActivityBall.sum fun X hX => field_multiple ?_ _
    have hp := small_legal (P := P) e.lev hX
    exact field_charge G e' (next_poly (P := P) P.odd hp.1) ((next_card _ X).trans hp.2.1)
  have hs := Spare.free F.critical F.small G.cp G.step E v.value
  have hv : ActivityBall A 0 1 P.κ (E.free v.value).val (2*C*Anchored.size v.value) :=
    ⟨hs.1,(Anchored.spec _).support,(Anchored.spec _).regular,hs.2⟩
  have hb := field_difference hv hd
  rw [ht,add_sub_cancel_right] at hb
  exact ⟨hb.nn,hb.large_le⟩

include room he in
theorem moving_deduct (F : Dynamics.Frame A g m C H) (h : v.Step v' C H) (hw : BeforeShift A {y} w v.value.val) :
    ∃ u : Sequence, BeforeShift A {parentMark P.L y} u v'.value.val ∧
      Deduction A g m (n+1) (parentMark P.L y) W
        (∑ X ∈ Flow.sm P.L y, |v.coeff X|) (seqOne A g m n 0 w) u False := by
  obtain ⟨q,hq⟩ := anchored_before room he F.critical e'.lev e'.mark
  let f := fun X => blendSeq (joinSeed A g m (n+1) (nextRegion P.L X) q) q (-1)
  let k := fun X => contact A g m (n+1) (nextRegion P.L X) e'.mark.val - e'.mark.val
  have h₁ (X) (hx : X ∈ Flow.sm P.L y) := small_legal (P := P) e.lev hx
  have h₂ (X) (hx : X ∈ Flow.sm P.L y) := next_poly (P := P) P.odd (h₁ X hx).1
  have hf (X) (hx : X ∈ Flow.sm P.L y) :
      BeforeShift A {parentMark P.L y} (f X) (k X) :=
    (join_other room F.critical (n+1) (h₂ X hx) hq).minus hq
  have h₃ := hw.one room he F.critical n
  rw [nextRegion,cover,image_singleton,image_singleton] at h₃
  have h₄ := h.exact_step
  rw [Frame.advance,Projection.rename_apply] at h₄
  rw [h₄] at h₃
  obtain ⟨u,hu,he'⟩ := h₃.deduct v.coeff f k hf
  change BeforeShift _ _ u (v'.value.val + v.adjustment e' - v.adjustment e') at hu
  rw [add_sub_cancel_right] at hu
  refine ⟨u,hu,_,v.coeff,f,le_rfl,?_,he'⟩
  intro X hx
  exact .field _ (h₂ X hx) ((next_card _ X).trans (h₁ X hx).2.1)
    (next_mem _ (h₁ X hx).2.2) ⟨_,e'.lev,e'.mark,q,hq⟩ rfl e'.real (linear_spare F e') rfl

end
end ConformalPhi4.Volume
