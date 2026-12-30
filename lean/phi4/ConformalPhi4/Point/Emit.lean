import ConformalPhi4.Point.Roster

/-! 两点同锚时，可在其他任意未合并根的环境中切换到差分轨道。
在终端无需再推进，未合并的单点逐项为零。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {n l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}
variable {p q : ι → Stage A} {ν : Limit.Law} (d : Limit.PointCase F U ν)

lemma read_at (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (hi : i ∈ s)
    {u v : ι → Sequence} (h : ∀ j ∈ s, j ≠ i → u j = v j) :
    readMany A g m n l s u = Volume.pinned A g m n l i (s.erase i) v (u i) := by
  rw [Volume.pinned,insert_erase hi]
  refine readMany_on _ _ _ _ _ fun j hj => ?_
  by_cases hji : j = i
  · rw [hji,Function.update_self]
  rw [Function.update_of_ne hji,h j hj hji]

include d in
lemma switch_pair (h : Ready g m r n l t s p) (hi : i ∈ s) (he : (p i).diff ≠ (p i).after) :
    readMany A g m n l s (fun j => ((p j).clean true).seq) -
      readMany A g m n l s (fun j => ((p j).clean false).seq) =
        readMany A g m n l s (fun j => ((p j).out true).seq) := by
  let u := fun j => ((p j).clean true).seq
  have hp := h.valid hi
  have hx : (p i).diff = true := by
    by_contra hn
    exact he (Bool.eq_false_iff.mpr hn |>.trans (Bool.eq_false_iff.mpr
      (fun h => hn (hp.after_le h))).symm)
  have hh (j) (hj : j ∈ s) (hne : j ≠ i) :
      (p j).clean true = (p j).clean false ∧ (p j).out = (p j).clean := by
    have hf := h.fixed hi hx hj hne
    have hv := h.valid hj
    exact ⟨(hv.fixed hf).2,hv.same (hf.trans (Bool.eq_false_iff.mpr
      fun hd => Bool.false_ne_true (hf.symm.trans (hv.after_le hd))).symm)⟩
  have e := (hp.joined he).1
  have ha := ((p i).out true).before.admitted
  rw [e] at ha
  have hd := pinned_blend d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical (u := u) (s := s.erase i)
    (fun j _ => ((p j).clean true).before.admitted) n l (notMem_erase i s)
    ((p i).clean true).before.admitted ((p i).clean false).before.admitted ha
  rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,← sub_eq_add_neg] at hd
  have h₁ := read_at A g m n l hi (u := u) (v := u) (fun _ _ _ => rfl)
  have h₂ := read_at A g m n l hi (u := fun j => ((p j).clean false).seq)
    (v := u) (fun j hj hn => congrArg Packet.seq (hh j hj hn).1.symm)
  have h₃ := read_at A g m n l hi (u := fun j => ((p j).out true).seq)
    (v := u) (fun j hj hn => by rw [(hh j hj hn).2])
  change readMany A g m n l s u - _ = _
  rw [h₁,h₂,h₃,e]
  exact hd.symm

include d in
theorem emit (h : Ready g m r n l t s p) :
    due A g m n l s p (fun _ => False) = emitted A g m n l s p := by
  simp only [due,Stage.select,if_false,emitted]
  by_cases hh : ∀ i ∈ s, (p i).diff = (p i).after
  · have he : changed s p = later s p := propext
      ⟨fun ⟨j,hj,hv⟩ => ⟨j,hj,(hh j hj).symm.trans hv⟩,
        fun ⟨j,hj,hv⟩ => ⟨j,hj,(hh j hj).trans hv⟩⟩
    rw [he]
    refine congrArg (readPair _) (funext fun b => readMany_on _ _ _ _ _ fun j hj => ?_)
    rw [(h.valid hj).same (hh j hj)]
  push Not at hh
  obtain ⟨i,hi,hd⟩ := hh
  have hc : (p i).diff = true := Bool.eq_true_of_not_eq_false fun he =>
    hd (he.trans (Bool.eq_false_iff.mpr (fun h' =>
      Bool.false_ne_true (he.symm.trans ((h.valid hi).after_le h')))).symm)
  have hl : ¬later s p := by
    rintro ⟨j,hj,ha⟩
    have := h.unique j hj i hi ((h.valid hj).after_le ha) hc
    subst j
    exact hd (hc.trans ha.symm)
  rw [readPair,if_pos (show changed s p from ⟨i,hi,hc⟩),readPair,if_neg hl]
  exact switch_pair d h hi hd

include d in
theorem emitted_end (h : Ready g m r n 0 t s p) :
    ‖emitted A g m n 0 s p‖ ≤ 2 * total s p := by
  apply contrast_le
  intro b
  have hb : ∏ i ∈ s, billLimit ((p i).out b).value ≤ total s p := by
    refine prod_le_prod (fun _ _ => bill_nn _) fun i hi => ?_
    have hf := h.fits i hi
    rw [Stage.Fit] at hf
    rcases hf.2.2 b with ho|ho
    · rw [bill_odd _ ho]
      exact (h.price_pos hi).le
    exact (bill_le _ ((p i).out b).loc).trans ((EndPoint.star_le F.small _).trans ho)
  let v := fun i => (p i).out b
  have ht := readMany_limit d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical (s := s) (u := fun i => (v i).seq)
    (fun j _ => (v j).before.admitted) n 0
  by_contra! h'
  obtain ⟨c,hc,hc'⟩ := exists_between h'
  exact hc'.not_ge (le_of_tendsto ht.norm ((Packet.bound_end v s d.ready.2.1 F.critical n
    (hb.trans_lt hc)).filter_mono alongVolume_le |>.mono fun _ hq => hq.le))

end
end ConformalPhi4.Point
