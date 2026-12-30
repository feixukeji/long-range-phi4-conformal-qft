import ConformalPhi4.Point.UnitRead

/-! 在剩余根的环境中收集给定的一次场。 -/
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

lemma pinned_on (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) {v : ι → Sequence}
    (h : ∀ j ∈ s, u j = v j) (i : ι) (w : Sequence) :
    pinned A g m n l i s u w = pinned A g m n l i s v w := by
  refine readMany_on _ _ _ _ _ fun j hj => ?_
  by_cases hj' : j = i
  · simp [hj']
  rw [Function.update_of_ne hj',Function.update_of_ne hj',h j ((mem_insert.mp hj).resolve_left hj')]

lemma seqContacts_single (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk)
    (hw : Admitted A (u i)) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], seqContacts A g m n B u {i} a =
      joinSeed A g m n B (u i) a := by
  filter_upwards [hw.field] with a ha _
  funext X φ
  obtain ⟨x,hx⟩ := ha φ
  change atField (siteContacts a A g m n B (fun j => u j a) {i}) φ X = _
  rw [siteContacts_at,unitPart,mixed_single]
  exact congrFun (collect_linear adj_refl (fun _ _ => adj_symm) _ _ _ hx) X

variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    (hu : ∀ j ∈ s, Admitted A (u j))

include room rt he hc hu in
theorem readMany_join (n l : ℕ) (hi : i ∉ s) (hB : IsPoly P.L 0 B) (hy : y ∈ B)
    {k : Data A} (hw : BeforeShift A {y} (u i) k) :
    readMany A g m n l (insert i s) u =
      pinned A g m n l i s u (joinSeed A g m n B (u i)) +
      ∑ t ∈ groups s, absorbed A g m n l B i s u {i} t := by
  have hv := admissible_update (i := i) hu hw.admitted
  rw [Function.update_eq_self] at hv
  have hh : readMany A g m n l (insert i s) u =
      ∑ t ∈ s.powerset, (1:ℂ) * absorbed A g m n l B i s u {i} t := by
    refine read_expand room rt he hc n l s.powerset (fun _ => 1) (fun t => insert i (s \ t))
      (fun t => Function.update u i (seqContacts A g m n B u ({i} ∪ t))) ?_ ?_
    · intro t ht
      rw [singleton_union]
      exact admissible_update (fun j hj => hu j (mem_sdiff.mp hj).1)
        (admitted_contacts room hc (fun j hj => hv j
          (insert_subset_insert i (mem_powerset.mp ht) hj)) n hB)
    filter_upwards [(eventually_all_finset s).mpr fun j hj => (hu j hj).field,hw.bound.choose_spec]
      with a hu' hw' _ φ
    have hx : At (residue a y) (atField (u i a) φ) := by
      intro X hn
      rw [atField,hw'.2 y (mem_singleton_self _) X hn]; rfl
    unfold observed densityMany Z
    rw [collect_root adj_refl (fun _ _ => adj_symm) hi hx (residue_mem_project a hy)
      (subset_univ _) (fun j hj => hu' j hj φ)]
    refine sum_congr rfl fun t ht => ?_
    rw [one_mul,singleton_union]
    have hn : i ∉ s \ t := fun h => hi (mem_sdiff.mp h).1
    refine Eq.trans ?_ (observed_pin (u := u) g m n hn
      ⟨_,field_contacts A g m n u (insert i t) hy a φ⟩).symm
    rw [seqContacts,siteContacts_at]
  rw [hh,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset s))]
  simp only [groups,one_mul]
  refine congrArg (· + _) ?_
  rw [absorbed,sdiff_empty,union_empty]
  apply readMany_congr
  filter_upwards [seqContacts_single A g m n B hw.admitted] with a ha _ j _
  by_cases hj : j = i
  · rw [hj,Function.update_self,Function.update_self,ha]
  rw [Function.update_of_ne hj,Function.update_of_ne hj]

end
end ConformalPhi4.Volume
