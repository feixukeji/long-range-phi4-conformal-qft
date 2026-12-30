import ConformalPhi4.Point.UnitLine

/-! §7 单位投影的多标记修正。收集操作的每个非空系数把
相应的所有标签并入同一活动度。 -/
open Finset
namespace ConformalPhi4.Point.Labels
noncomputable section
open BMS Polymer Extraction Ins Volume Classical
set_option maxHeartbeats 1700000
variable {τ ι E : Type} [DecidableEq ι] [AddCommGroup E]
  {T : τ → τ → Prop} {x : τ} {B Λ : Finset τ}
  {s t : Finset ι} {i : ι}
  {v : τ → ℂ} {K : Finset τ → ℂ} {w : ι → Finset τ → ℂ}

lemma subset_unique (p q : Finset ι → E)
    (h : ∀ t ⊆ s, (∑ u ∈ t.powerset, q u) = p t) : coeff p s = q s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he := (reconstruct p s).trans (h s subset_rfl).symm
    rw [← add_sum_erase _ (coeff p) (mem_powerset_self s),
      ← add_sum_erase _ q (mem_powerset_self s)] at he
    have ht : ∑ t ∈ s.powerset.erase s, coeff p t = ∑ t ∈ s.powerset.erase s, q t := by
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨hne,hm⟩ := mem_erase.mp ht
      have hs := mem_powerset.mp hm
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩) fun u hu => h u (hu.trans hs)
    rw [ht] at he
    exact add_right_cancel he

lemma triangle (f : Finset ι → Finset ι → E) (s : Finset ι) :
    (∑ u ∈ s.powerset, ∑ t ∈ u.powerset, f t (u \ t)) =
      ∑ t ∈ s.powerset, ∑ u ∈ (s \ t).powerset, f t u := by
  have he : (∑ u ∈ s.powerset, ∑ t ∈ u.powerset, f t (u \ t)) =
      ∑ t ∈ s.powerset, ∑ u ∈ s.powerset.filter (fun u => t ⊆ u), f t (u \ t) := by
    refine sum_comm' fun a b => ?_
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h,h.2.trans h.1⟩,fun h => h.1⟩
  rw [he]
  refine sum_congr rfl fun t ht => ?_
  have hs := mem_powerset.mp ht
  refine sum_bij (fun u _ => u \ t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hu).1) subset_rfl)
  · intro u hu v hv h
    rw [← sdiff_union_of_subset (mem_filter.mp hu).2,h,sdiff_union_of_subset (mem_filter.mp hv).2]
  intro u hu
  have hh := mem_powerset.mp hu
  refine ⟨u ∪ t,mem_filter.mpr ⟨mem_powerset.mpr (union_subset
    (hh.trans sdiff_subset) hs),subset_union_right⟩,?_⟩
  ext i; simp only [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,(mem_sdiff.mp (hh h)).2⟩⟩

def unitPart (T : τ → τ → Prop) (B : Finset τ) (v : τ → ℂ) (K : Finset τ → ℂ)
    (w : ι → Finset τ → ℂ) (s : Finset ι) :=
  Labels.mixed (collect T B v) K w s

lemma part_at (T : τ → τ → Prop) (B : Finset τ) (v : τ → ℂ) (K : Finset τ → ℂ)
    (hi : i ∈ s) (hw : At x (w i)) : At x (unitPart T B v K w s) := by
  rw [unitPart,← insert_erase hi,mixed_insert _ _ _ (notMem_erase _ _)]
  intro X hx
  rw [Point.Labels.coeff,Finset.sum_apply]
  exact sum_eq_zero fun t _ => by
    rw [Pi.smul_apply,collect_diff T B v _ hw X hx,smul_zero]

lemma part_anchor (T : τ → τ → Prop) (v : τ → ℂ) (K : Finset τ → ℂ) (w : ι → Finset τ → ℂ)
    (s : Finset ι) (hx : x ∈ B) : At x (unitPart T B v K w s) := by
  intro X hX
  simp only [unitPart,Labels.mixed,Point.Labels.coeff,Finset.sum_apply,Pi.smul_apply]
  exact sum_eq_zero fun t _ => by rw [collect_at T v _ hx X hX,smul_zero]

def around (T : τ → τ → Prop) (Λ : Finset τ) (v : τ → ℂ) (K : Finset τ → ℂ)
    (w : ι → Finset τ → ℂ) (s : Finset ι) (p : Finset τ → ℂ) :=
  Labels.mixed (fun k => insertOne T Λ v k p) K w s

variable (hr : ∀ i, T i i) (hs : ∀ i j, T i j → T j i)
    (hB : B ⊆ Λ) (hw : ∀ i ∈ s, ∃ x, At x (w i))

include hr hw in
lemma part_omit (ht : t ⊆ s) (B Λ : Finset τ) (v : τ → ℂ) (K : Finset τ → ℂ) :
    insertOne T Λ v (corners K w (s \ t)) (unitPart T B v K w t) =
      insertOne T Λ v (corners K w s) (unitPart T B v K w t) := by
  refine sum_congr rfl fun X _ => ?_
  by_cases hz : unitPart T B v K w t X = 0
  · simp only [hz,zero_mul]
  refine congrArg (_ * ·) (gOut_congr hr (fun _ _ _ => rfl) ?_)
  intro Y _ hd
  simp only [corners,Pi.add_apply,Finset.sum_apply]
  conv_rhs => rw [← sdiff_union_of_subset ht]
  rw [sum_union sdiff_disjoint]
  have he : ∑ i ∈ t, w i Y = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨x,hx⟩ := hw i (ht hi)
    exact hx Y (disjoint_left.mp hd (by_contra fun hn => hz (part_at T B v K hi hx X hn)))
  rw [he,add_zero]

include hr hs hB hw in
theorem unit_expansion (v : τ → ℂ) (K : Finset τ → ℂ) :
    Labels.mixed (gasOn T Λ v) K w s =
      ∑ t ∈ s.powerset, around T Λ v K w (s \ t) (unitPart T B v K w t) := by
  refine subset_unique _ (fun u => ∑ t ∈ u.powerset,
    around T Λ v K w (u \ t) (unitPart T B v K w t)) ?_
  intro u hu
  rw [triangle (fun t r => around T Λ v K w r (unitPart T B v K w t))]
  refine Eq.trans (sum_congr rfl (g := fun t =>
    insertOne T Λ v (corners K w u) (unitPart T B v K w t)) ?_) ?_
  · intro t ht
    unfold around Labels.mixed
    rw [reconstruct]
    exact part_omit hr (fun i hi => hw i (hu hi)) (mem_powerset.mp ht) B Λ v K
  rw [← collect_gas hr hs hB]
  have he : ∑ t ∈ u.powerset, unitPart T B v K w t = collect T B v (corners K w u) :=
    reconstruct _ _
  conv_rhs => rw [← he]
  simp only [insertOne,Finset.sum_apply,sum_mul]
  rw [sum_comm]

end
end ConformalPhi4.Point.Labels
