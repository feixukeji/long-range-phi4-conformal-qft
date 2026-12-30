import ConformalPhi4.Volume.Iteration

/-! Consequences of MarkInput for the infinite-lattice comparison sequence.
The starting regulator can be enlarged. Subsequent inputs have regulator κ. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m κ c C R : ℝ} {k : Family A} {j : E3 → ℝ}
  {B : Finset Blk} {L : ℕ}

def nextRegion (L : ℕ) (B : Finset Blk) := (cover L B).image (blockAtLayer 0)

theorem cover_poly (ho : Odd L) (hb : IsPoly L 0 B) : IsPoly L 1 (cover L B) := by
  refine ⟨Step.conn_image (q := up (L := L)) (fun x y => tch_mono (sub_up ho x) (sub_up ho y)) hb.1,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact congrArg (· + 1) (hb.2 x hx)

theorem Located.next (hj : Located B j) (ho : Odd L) (d : ℝ) :
    Located (nextRegion L B) (nextSource L d j) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  refine ⟨nextSource_BC hp d hj.1,fun x hx => ?_⟩
  obtain ⟨b,hb,he⟩ := hj.2 _ (right_ne_zero_of_mul hx)
  refine ⟨_,mem_image_of_mem (blockAtLayer 0) (mem_image_of_mem (up (L := L)) hb),?_⟩
  exact shrink_cube ho b ⟨_,he,inv_smul_smul₀ hp.ne' x⟩

theorem located_zero (B : Finset Blk) : Located B 0 :=
  ⟨⟨measurable_const,⟨0,fun _ => by simp⟩,⟨0,fun _ _ => rfl⟩⟩,fun _ h => (h rfl).elim⟩

theorem large_anti {κ' : ℝ} (hu : κ ≤ κ') (A : D.Dynamics P ε) (i : ℕ) (w : Data A) :
    large A i 0 κ' w ≤ large A i 0 κ w := by
  unfold large globalFieldNorm fieldNorm
  apply polymerNorm_mono_poly
  intro X _
  apply iSup_mono
  intro φ
  apply ENNReal.div_le_div_left
  apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu
    (show 0 ≤ gradientEnergy φ from sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      split <;> positivity))

theorem Input.enlarged (h : Input A P.κ B k) : Input A (2*P.κ) B k :=
  ⟨h.1,h.2.1,ne_top_of_le_ne_top h.2.2.1
    (large_anti (by linarith [P.κp] : P.κ ≤ 2*P.κ) A 0 _),h.2.2.2⟩

def FiniteAt (A : D.Dynamics P ε) (i : ℕ) (κ : ℝ) (w : Data A) : Prop :=
  large A i 0 κ w ≠ ⊤ ∧ star A i 0 w ≠ ⊤

lemma Costs.finite {u v : Data A} (h : Costs A κ c u v) (hf : FiniteAt A 0 κ u) :
    FiniteAt A 1 P.κ v := by
  have hm : mixed A 0 κ u ≠ ⊤ :=
    (max_lt_iff.mpr ⟨lt_top_iff_ne_top.mpr hf.2,
      lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.1)⟩).ne
  exact ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.1) h.1,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)
      ((le_max_left _ _).trans h.2)⟩

lemma FiniteAt.add {u v : Data A} (hu : FiniteAt A 1 P.κ u) (hv : FiniteAt A 1 P.κ v)
    (ru : ∀ X, Regular (u X)) (rv : ∀ X, Regular (v X)) : FiniteAt A 1 P.κ (u+v) := by
  constructor
  · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu.1,hv.1⟩) ?_
    unfold large globalFieldNorm
    refine (polymerNorm_mono_poly ?_).trans (polymerNorm_add_le _ _ _ _ _)
    intro X _
    obtain ⟨U,hU⟩ := ru X
    obtain ⟨V,hV⟩ := rv X
    simp only [Pi.add_apply,← hU,← hV]
    exact fieldNorm_add_le _ _ U V
  · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu.2,hv.2⟩) ?_
    unfold star globalZeroNorm
    refine (polymerNorm_mono_poly ?_).trans (polymerNorm_add_le _ _ _ _ _)
    intro X _
    obtain ⟨U,hU⟩ := ru X
    obtain ⟨V,hV⟩ := rv X
    simp only [Pi.add_apply,← hU,← hV]
    exact fieldJet_add_le U V _ _

theorem AtMark.relabel {u : Data A} (h : AtMark A 1 (cover P.L B) u)
    (hb : IsPoly P.L 0 B) (hf : FiniteAt A 1 P.κ u) :
    ∃ k : Family A, Input A P.κ (nextRegion P.L B) k ∧
      values k = relabelRemainder P.L 0 1 u := by
  let v := relabelRemainder P.L 0 1 u
  have hr (X) : Regular (v X) := by
    by_cases hx : IsPoly P.L 0 X
    · exact relabelRemainder_regular P.odd.pos (fun Y _ => h.2.2 Y) X hx
    · rw [show v X = fun _ => 0 from funext (relabelRemainder_supported u X hx)]
      exact Regular.const _
  let k : Family A := fun X => (hr X).choose
  have he : values k = v := funext fun X => (hr X).choose_spec
  have hd (X) (_ : IsPoly P.L 1 X) : ContDiff ℝ 9 (u X) := by
    obtain ⟨J,hJ⟩ := h.2.2 X
    rw [← hJ]; exact J.smooth
  refine ⟨k,?_,he⟩
  unfold Input
  rw [he]
  refine ⟨isPoly_blockAtLayer P.odd.pos (cover_poly P.odd hb),
    ⟨relabelRemainder_supported _,?_,hr⟩,?_⟩
  · intro X hn φ
    unfold v relabelRemainder
    split_ifs with hx
    · apply h.2.1
      intro hh
      apply hn
      have ht := image_subset_image (f := blockAtLayer 0) hh
      rwa [image_blockAtLayer_image hx.2] at ht
    · rfl
  · unfold large star v
    rw [relabelRemainder_globalFieldNorm P.odd.pos _ _ _ hd,
      relabelRemainder_globalZeroNorm P.odd.pos _ _ hd]
    exact hf

variable (src : SourceEstimate D P ε R C) (sh : ShiftEstimate D P ε c)
  (hc : A.Critical g m) (hR : 0 ≤ R)
include src sh hc hR

theorem sourced_next (n : ℕ) (hk : Input A (2*P.κ) B k) (hj : Located B j) (ht : mass j ≤ R) :
    ∃ u : Family A, Input A P.κ (nextRegion P.L B) u ∧
      values u = relabelRemainder P.L 0 1 (oneMark A g m n j (values k)) := by
  have h := src A g m hc n _ (Or.inr rfl) B k hk
  obtain ⟨hw,he,_⟩ := h j hj ht
  have h₀ := (h 0 (located_zero _) (by simpa [mass] using hR)).1
  have hv := (sh A g m hc n B k hk).finite hk.2.2
  have hd := he.finite hk.2.2
  have hf := hd.add hv (fun X => (hw.2.2 X).sub (h₀.2.2 X)) h₀.2.2
  rw [sub_add_cancel] at hf
  exact hw.relabel hk.1 hf

end
end ConformalPhi4.Volume
