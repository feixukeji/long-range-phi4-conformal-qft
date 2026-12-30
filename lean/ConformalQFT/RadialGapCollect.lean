import ConformalQFT.RadialGapMerge

/-! Exact identities for replacing a single moving representative in the
presence of the remaining labels. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Point.Labels Polymer Extraction Ins Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r : ℕ}
    {ι : Type} [DecidableEq ι] {s : Finset ι} {i : ι} {u v : ι → Sequence}
    {w w' : Sequence} {W : Finset Blk} {y : Blk} {a b : ℝ}
    {α : Type} {S : Finset α} [NeZero P.L]

def pinAt (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (i : ι) (s : Finset ι)
    (u : ι → Sequence) (w : Sequence) : Cylinder :=
  many A g m n (insert i s) (Function.update u i w)

def hit (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (W : Finset Blk)
    (i : ι) (s : Finset ι) (u : ι → Sequence) (e : Finset ι) :=
  pinAt A g m n i (s \ e) u (seqContacts A g m n W u (insert i e))

lemma pin_eq (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (i : ι) (hu : ∀ j ∈ s, u j = v j)
    (w : Sequence) : pinAt A g m n i s u w = pinAt A g m n i s v w := by
  refine many_eq _ _ _ _ fun j hj => ?_
  by_cases h : j = i
  · simp [h]
  rw [Function.update_of_ne h,Function.update_of_ne h,hu j ((mem_insert.mp hj).resolve_left h)]

lemma pin_linear (g m : ℝ) (n : ℕ) (hi : i ∉ s)
    (hw : Admitted A w) (hw' : Admitted A w') (c : α → ℝ) (f : α → Sequence)
    (hf : ∀ b ∈ S, Admitted A (f b))
    (h : ∀ a, ∀ [NeZero a], ∀ φ, atField (w a) φ =
      atField (w' a) φ + ∑ b ∈ S, (c b:ℂ) • atField (f b a) φ) :
    Same (∑ b ∈ S, c b • pinAt A g m n i s u (f b))
      (pinAt A g m n i s u w - pinAt A g m n i s u w') := by
  let β := Option α
  let d := fun j : β => Option.elim j 1 (fun b => (c b:ℂ))
  let z := fun j : β => Option.elim j w' f
  have ha : ∀ j ∈ S.insertNone, Admitted A (z j) := by
    rintro (_|j) hj
    · exact hw'
    exact hf _ (by simpa using hj)
  filter_upwards [hw.field,(eventually_all_finset S.insertNone).mpr fun j hj =>
    (ha j hj).field] with a hv hv' _ φ _
  have he : atField (w a) φ = ∑ j ∈ S.insertNone, d j • atField (z j a) φ := by
    rw [sum_insertNone]
    simpa only [d,z,Option.elim_none,Option.elim_some,one_smul] using h a φ
  have hh : pinAt A g m n i s u w a φ =
      ∑ j ∈ S.insertNone, d j * pinAt A g m n i s u (z j) a φ := by
    unfold pinAt many
    rw [observed_pin _ _ _ hi (hv φ),he,around_sum]
    exact sum_congr rfl fun j hj => congrArg (d j * ·) (observed_pin _ _ _ hi (hv' j hj φ)).symm
  rw [sum_insertNone] at hh
  simp only [d,z,Option.elim_none,Option.elim_some,one_mul] at hh
  rw [sum_cylinder]
  change _ = pinAt A g m n i s u w a φ - pinAt A g m n i s u w' a φ
  rw [hh,add_sub_cancel_left]
  exact sum_congr rfl fun j _ => Complex.real_smul

lemma pin_blend (g m : ℝ) (n : ℕ) (hi : i ∉ s) (hw : Admitted A w)
    (hv : Admitted A w') (hb : Admitted A (blendSeq w w' (-1))) :
    Same (pinAt A g m n i s u w - pinAt A g m n i s u w')
      (pinAt A g m n i s u (blendSeq w w' (-1))) := by
  have ht := pin_linear (u := u) g m n hi hb hw (S := {()}) (fun _ => -1)
    (fun _ => w') (fun _ _ => hv) (fun _ _ _ => by rw [sum_singleton]; rfl)
  rw [sum_singleton,neg_one_smul] at ht
  filter_upwards [ht] with a ha _ φ hp
  have he : -(pinAt A g m n i s u w' a φ) =
      pinAt A g m n i s u (blendSeq w w' (-1)) a φ - pinAt A g m n i s u w a φ := ha φ hp
  change pinAt A g m n i s u w a φ - pinAt A g m n i s u w' a φ = _
  exact (sub_eq_iff_eq_add'.mp he.symm).symm

lemma hit_identity (g m : ℝ) (n : ℕ) (hi : i ∉ s) (hy : y ∈ W)
    (hu : ∀ j ∈ s, Admitted A (u j)) {v : Data A} (hw : BeforeShift A {y} (u i) v) :
    Same (∑ e ∈ groups s, hit A g m n W i s u e)
      (many A g m n (insert i s) u - pinAt A g m n i s u (joinSeed A g m n W (u i))) := by
  filter_upwards [(eventually_all_finset s).mpr fun j hj => (hu j hj).field,
    hw.bound.choose_spec,seqContacts_single (i := i) (u := u) A g m n W hw.admitted]
    with a hu' hw' hq _ φ _
  have hx : At (residue a y) (atField (u i a) φ) := by
    intro X hn
    rw [atField,hw'.2 y (mem_singleton_self _) X hn]; rfl
  have hh : many A g m n (insert i s) u a φ =
      ∑ t ∈ s.powerset, hit A g m n W i s u t a φ := by
    unfold many observed densityMany Z
    rw [collect_root adj_refl (fun _ _ => adj_symm) hi hx (residue_mem_project a hy)
      (subset_univ _) (fun j hj => hu' j hj φ)]
    refine sum_congr rfl fun t _ => ?_
    have hn : i ∉ s \ t := fun h => hi (mem_sdiff.mp h).1
    refine Eq.trans ?_ (observed_pin (u := u) g m n hn
      ⟨_,field_contacts A g m n u (insert i t) hy a φ⟩).symm
    rw [seqContacts,siteContacts_at]
  have h₀ : hit A g m n W i s u ∅ a φ = pinAt A g m n i s u (joinSeed A g m n W (u i)) a φ := by
    rw [hit,sdiff_empty]
    unfold pinAt many observed densityMany
    refine coeff_congr fun t _ => ?_
    rw [corners,corners]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    by_cases hj : j = i
    · rw [hj,Function.update_self,Function.update_self, show insert i ∅ = ({i} : Finset ι) from rfl,hq]
    rw [Function.update_of_ne hj, Function.update_of_ne hj]
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset s)),h₀] at hh
  rw [sum_cylinder]
  exact (sub_eq_iff_eq_add'.mpr hh).symm

lemma debit_identity (d : Limit.PointCase F U ν) (n : ℕ) (hi : i ∉ s)
    (hu : ∀ j ∈ s, Admitted A (u j)) (hp : Debit A g m n y a w False) :
    ∃ (W : Finset Blk) (z : Packet A), IsPoly P.L 0 W ∧ W.card ≤ 8 ∧ y ∈ W ∧
      z.site = y ∧ z.IsReal ∧ Spare z.value a ∧
      Same (-(∑ e ∈ groups s, hit A g m n W i s (Function.update u i z.seq) e))
        (pinAt A g m n i s u w) := by
  cases hp with
  | unit h => contradiction
  | field W hW h₈ hy z hz hre hs he =>
    refine ⟨W,z,hW,h₈,hy,hz,hre,hs,?_⟩
    let q := Function.update u i z.seq
    have hq (j) (hj : j ∈ s) : q j = u j :=
      Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) ..
    have hqi : q i = z.seq := Function.update_self ..
    have hm := hit_identity g m n hi hy
      (u := q) (fun j hj => by rw [hq j hj]; exact hu j hj)
      (v := z.value.val) (by rw [hqi,← hz]; exact z.before)
    rw [hqi,pin_eq A g m n i hq] at hm
    have hj := join_other d.ready.1 F.critical n hW z.before
    have hb := pin_blend (u := u) g m n hi hj.admitted z.before.admitted
      (hj.minus z.before).admitted
    rw [he]
    filter_upwards [hm,hb] with c h₁ h₂ _ φ hφ
    change -((∑ e ∈ groups s, hit A g m n W i s q e) c φ) = _
    rw [h₁ φ hφ,← h₂ φ hφ]
    exact neg_sub _ _

end
end ConformalQFT.Radial.Mark
