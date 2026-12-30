import ConformalPhi4.Point.Evaluation

/-! 多标记环境中单位和一次场的确切收集公式。 -/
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

lemma readMany_congr (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) {v : ι → Sequence}
    (h : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ j ∈ s, u j a = v j a) :
    readMany A g m n l s u = readMany A g m n l s v := by
  have ht : Tendsto (fun q => sideAt P.L q l) atTop atTop := tendsto_atTop_mono
    (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos _ _)) tendsto_id
  unfold readMany limUnder
  apply congrArg lim
  apply Filter.map_congr
  filter_upwards [(ht.eventually h).filter_mono alongVolume_le] with q hq
  unfold finiteRead manyPayoff manyRun
  have he : observed (sideAt P.L q l) A g m n s u = observed (sideAt P.L q l) A g m n s v := by
    funext φ
    unfold observed densityMany
    refine coeff_congr fun t ht => ?_
    rw [corners,corners]
    exact congrArg (fun p => Z _ (_ + p)) (sum_congr rfl (fun j hj => by dsimp only; rw [hq j (ht hj)]))
  unfold observed at he
  rw [he]

lemma readMany_on (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) {v : ι → Sequence}
    (h : ∀ j ∈ s, u j = v j) :
    readMany A g m n l s u = readMany A g m n l s v :=
  readMany_congr _ _ _ _ _ (Eventually.of_forall fun _ _ j hj => by rw [h j hj])

lemma pinned_self (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (i : ι) (s : Finset ι)
    (u : ι → Sequence) :
    pinned A g m n l i s u (u i) = readMany A g m n l (insert i s) u := by
  rw [pinned,Function.update_eq_self]

lemma field_contacts (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (u : ι → Sequence) (r : Finset ι) (hy : y ∈ B) (a : ℕ) [NeZero a] (φ : Sm) :
    At (residue a y) (atField (seqContacts A g m n B u r a) φ) := by
  rw [seqContacts,siteContacts_at]
  exact part_anchor _ _ _ _ _ (residue_mem_project a hy)

variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    (hu : ∀ j ∈ s, Admitted A (u j))

include room hc hu in
lemma admitted_contacts (n : ℕ) (hB : IsPoly P.L 0 B) :
    Admitted A (seqContacts A g m n B u s) := by
  choose! c h using fun j hj => hu j hj
  obtain ⟨x,hx⟩ := hB.1.1
  refine ⟨sitePrice P B s c,?_⟩
  filter_upwards [(eventually_all_finset s).mpr h,eventually_ge_atTop 29] with a hh ha _
  refine ⟨contacts_norm room.toRoom ha hc n hB (w := fun j => u j a)
    (fun j hj => (hh j hj).1) (fun j hj => (hh j hj).2),residue a x,?_⟩
  exact fun X hn => funext fun φ => field_contacts A g m n u s hx a φ X hn

def absorbed (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (B : Finset Blk)
    (i : ι) (s : Finset ι) (u : ι → Sequence) (r t : Finset ι) :=
  pinned A g m n l i (s \ t) u (seqContacts A g m n B u (r ∪ t))

include room rt he hc hu in
theorem readMany_unit (n l : ℕ) (hi : i ∉ s) (hB : IsPoly P.L 0 B) :
    readMany A g m n l s u = pinned A g m n l i s u (unitSeed A g m n B) +
      ∑ t ∈ groups s, absorbed A g m n l B i s u ∅ t := by
  obtain ⟨y,hy⟩ := hB.1.1
  have heq : seqContacts A g m n B u ∅ = unitSeed A g m n B := by
    funext a _
    rw [seqContacts,siteContacts,Point.Labels.mixed,coeff_empty,corners,sum_empty,add_zero]
    rfl
  have hh : readMany A g m n l s u =
      ∑ t ∈ s.powerset, (1:ℂ) * absorbed A g m n l B i s u ∅ t := by
    refine read_expand room rt he hc n l s.powerset (fun _ => 1) (fun t => insert i (s \ t))
      (fun t => Function.update u i (seqContacts A g m n B u (∅ ∪ t))) ?_ ?_
    · intro t ht
      rw [empty_union]
      exact admissible_update (fun j hj => hu j (mem_sdiff.mp hj).1)
        (admitted_contacts room hc (fun j hj => hu j (mem_powerset.mp ht hj)) n hB)
    filter_upwards [(eventually_all_finset s).mpr fun j hj => (hu j hj).field] with a hu' _ φ
    unfold observed densityMany Z
    rw [unit_expansion adj_refl (fun _ _ => adj_symm) (subset_univ (project a B))
      (fun j hj => hu' j hj φ)]
    refine sum_congr rfl fun t ht => ?_
    rw [one_mul,empty_union]
    have hn : i ∉ s \ t := fun h => hi (mem_sdiff.mp h).1
    refine Eq.trans ?_ (observed_pin (u := u) g m n hn
      ⟨_,field_contacts A g m n u t hy a φ⟩).symm
    rw [seqContacts,siteContacts_at]
  rw [hh,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset s))]
  simp only [groups,one_mul,absorbed,sdiff_empty,union_empty,heq]

end
end ConformalPhi4.Volume
