import ConformalPhi4.Point.Deduction

/-! 任意合并根的归一化。原环面代表推进后只扣小覆盖上的单位，
同时得到对下一步的真正收缩和指数权的恢复。 -/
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

omit [NeZero P.L] in
lemma Weighted.of_spare (h : Spare p.value a) : Weighted 1 p a :=
  ⟨h.1,(Anchored.spec _).support,(Anchored.spec _).regular,h.2⟩

omit [NeZero P.L] in
lemma Weighted.size {t : ℝ} (h : Weighted t p a) (ht : 0 ≤ t) :
    Anchored.size p.value ≤ a := by
  apply (ENNReal.ofReal_le_ofReal_iff h.nn).mp
  rw [Anchored.size_eq]
  exact (ActivityBall.drop h ht).large_le

include room he in
theorem free_before {v : A.V y} (F : Dynamics.Frame A g m C H)
    (E : Operators A g m C H n y) (hw : BeforeShift A {y} w v.val) :
    BeforeShift A {parentMark P.L y} (seqOne A g m n 0 w) (E.free v).val := by
  have h := hw.one room he F.critical n
  rw [nextRegion,cover,image_singleton,image_singleton] at h
  rw [E.free_formula F.critical,Projection.rename_apply]
  exact h

include G room he in
theorem packet_free (n : ℕ) (p : Packet A) (hr : p.IsReal) :
    ∃ z : Packet A, z.site = parentMark P.L p.site ∧ z.seq = seqOne A g m n 0 p.seq ∧
      z.IsReal ∧ Spare z.value (2*C*Anchored.size p.value) := by
  obtain ⟨_,_,ops⟩ := G.ops
  obtain ⟨E,_⟩ := ops.maps n p.site
  exact ⟨⟨_,rfl,_,_,free_before room he F E p.before⟩,rfl,rfl,E.real F.critical _ hr,
    Spare.free F.critical F.small G.cp G.step E p.value⟩

include G room he in
theorem packet_contract (hs : RegionSmall P H ε) (n : ℕ) (p : Packet A) (hr : p.IsReal) :
    ∃ z : Packet A, z.site = parentMark P.L p.site ∧ z.IsReal ∧
      Anchored.size z.value ≤ Abstract.rate P.L (scalingDimension ε) * Anchored.size p.value ∧
      Spare z.value (remCap P C * Anchored.size p.value) ∧
      Deduction A g m (n+1) z.site (wickPrice P ε .linear)
        (movingPrice P * Anchored.size p.value) (seqOne A g m n 0 p.seq) z.seq True := by
  obtain ⟨_,_,ops⟩ := G.ops
  obtain ⟨E,_⟩ := ops.maps n p.site
  obtain ⟨Z⟩ := F.critical.cover_units F.ready F.units p.loc n
  let d := A.movingCoeff g m n false p.value
  let v := Z.remainder E p.value
  let f := fun X => unitSeed A g m (n+1) (nextRegion P.L X)
  let S := Flow.sm P.L p.site
  have hp (X) (hx : X ∈ S) := small_legal (P := P) p.loc hx
  have hf (X) (hx : X ∈ S) :
      BeforeShift A {parentMark P.L p.site} (f X) (Z.unit X).val := by
    rw [Z.exact_unit X hx]
    exact (unit_before room.toRoom F.critical (n+1) (next_poly (P := P) P.odd (hp X hx).1)).root
      (next_mem _ (hp X hx).2.2)
  obtain ⟨w,hw,hw'⟩ := (free_before room he F E p.before).deduct d f (fun X => (Z.unit X).val) hf
  have hwv : BeforeShift A {parentMark P.L p.site} w v.val := by
    unfold v
    rw [CoverUnits.remainder,CoverUnits.subtractors,Submodule.coe_sub,
      Submodule.coe_sum]
    simp only [Submodule.coe_smul_of_tower]
    exact hw
  have ht := Z.contraction F.critical F.small p.loc E F.large hs ⟨p.value,hr⟩
  have hd : (∑ X ∈ S, |d X|) ≤ movingPrice P * Anchored.size p.value :=
    (CoverUnits.total_scalar F.critical F.small p.loc p.value n).trans
      (mul_le_mul_of_nonneg_left (PairPlan.component_size false _) (movingPrice_pos P).le)
  refine ⟨⟨_,rfl,v,w,hwv⟩,rfl,ht.1,ht.2.1,?_,S,d,f,hd,?_,hw'⟩
  · have hu (X) (hx : X ∈ S) : Spare (Z.unit X) (mobileCap P) :=
      F.mobile_spare (next_poly (P := P) P.odd (hp X hx).1) G.spare ((next_card _ _).trans (hp X hx).2.1) _
        (Z.exact_unit X hx)
    refine (sub_family (Spare.free F.critical F.small G.cp G.step E p.value) S Z.unit d hu).mono
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (zero_le_one.trans (mobile_one P)))).trans_eq ?_)
    unfold remCap
    ring
  intro X hx
  exact .unit trivial _ (next_poly (P := P) P.odd (hp X hx).1) ((next_card _ _).trans (hp X hx).2.1)
    (next_mem _ (hp X hx).2.2) rfl

end
end ConformalPhi4.Volume
