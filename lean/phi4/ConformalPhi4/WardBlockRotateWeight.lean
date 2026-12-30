import ConformalPhi4.WardBlockRotation

/-! Rotation of the Wick weights and the small sets in the extraction. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp FluctuationLaw
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
local instance (priority := high) rotWeightEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L] {φ ψ : Sm} {t : Grid}

open private relatedFields_shift from ConformalPhi4.BMSExtractionSymmetry

lemma potential_rot (t : Grid) {σ : ℕ} (hσ : 2 ≤ σ) (g m : ℂ) (c : ℝ)
    (X : Finset Blk) (φ : Sm) :
    potential Set.univ g m c (restrictSmooth σ hσ (X.image (translateBlock t))
      (shiftSmooth (offset t) φ)) =
    potential Set.univ g m c (restrictSmooth σ hσ X φ) :=
  GridShift.potential_eq (a := t) (relatedFields_shift t X φ) g m c

lemma bare_rot (hp : φ ∈ periodicSet a) (t : Grid) (g m c : ℝ) (i : Site a) :
    bare g m c (shiftSmooth (offset t) φ) (rot a t i) = bare g m c φ i := by
  have he := potential_rot t (by decide : 2 ≤ 6) g m c {sectionCell i} φ
  rw [image_singleton] at he
  rw [← section_residue i,rot_residue,residue,residue,bare_potential (by decide : 2 ≤ 6)
    (NeZero.pos a) (shift_per hp _) _ _ _ (translateBlock t (sectionCell i)),
    bare_potential (by decide : 2 ≤ 6) (NeZero.pos a) hp _ _ _ (sectionCell i),he]

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  [NeZero P.L]
variable (hc : A.Critical g m) (ha : 29 ≤ a) (hp : φ ∈ periodicSet a)

include hp in
lemma v_rot (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (t : Grid) (i : Site (a*P.L)) :
    (actual a A g m n (shiftSmooth (offset t) φ)).v (rot _ (stretch P.L t) i) =
      (actual a A g m n φ).v i := by
  have hd : down P.L ε φ ∈ periodicSet (↑(a*P.L):ℝ) := by
    rw [Nat.cast_mul]; exact down_periodic P.odd.pos hp ε
  unfold actual Slice.initial
  rw [down_shift P.odd.pos,← shift_stretch]
  exact bare_rot hd _ _ _ _ _

include hp in
lemma p_rot (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (t : Grid) (i : Site (a*P.L))
    {ζ : Sm} (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) :
    (actual a A g m n (shiftSmooth (offset t) φ)).p (rot _ (stretch P.L t) i)
      (shiftSmooth (offset (stretch P.L t)) ζ) = (actual a A g m n φ).p i ζ := by
  have hd : down P.L ε φ ∈ periodicSet (↑(a*P.L):ℝ) := by
    rw [Nat.cast_mul]; exact down_periodic P.odd.pos hp ε
  unfold actual Slice.initial
  rw [down_shift P.odd.pos,← shift_stretch]
  exact congrArg₂ (· - ·) (bare_rot (down_add_periodic hp hz ε) _ _ _ _ i)
    (bare_rot hd _ _ _ _ i)

include hc hp ha in
omit [NeZero P.L] in
theorem counter_rot (n : ℕ) (t : Grid) {X : Finset (Site a)} (hX : X ∈ small a)
    {i : Site a} (hi : i ∈ X) :
    let S := actual a A g m n φ
    let S' := actual a A g m n (shiftSmooth (offset t) φ)
    S'.F₀ (X.image (rot a t)) (rot a t i) = S.F₀ X i ∧
      S'.F₁ (X.image (rot a t)) (rot a t i) = S.F₁ X i := by
  let l := upper rep i
  have hl : residue a l = i := reduce_rep i
  have hx : X ∈ (sm P.L l).image (project a) := by
    have hm := project_small (a := a) (by omega) P.odd.pos l
    rw [hl] at hm
    have hi' : X ∈ (sm P.L l).image (project a) := by
      have hme := congrArg (fun Z : Finset (Finset (Site a)) => X ∈ Z) hm
      have hh := Eq.mpr hme (by simp only [mem_filter]; exact ⟨hX,hi⟩)
      convert! hh using 1; congr!
    exact hi'
  obtain ⟨W,hw,rfl⟩ := mem_image.mp hx
  have hh : W.image (translateBlock t) ∈ sm P.L (translateBlock t l) := by
    rw [← sm_translate P.odd.pos]; exact mem_image_of_mem _ hw
  have h₁ := actual_zero (a := a) ha hc n φ (l := l) rfl hw
  have h₂ := actual_field ha hc n hp (l := l) rfl hw
  have h₁' := actual_zero (a := a) ha hc n (shiftSmooth (offset t) φ) (l := translateBlock t l) rfl hh
  have h₂' := actual_field ha hc n (shift_per hp (offset t)) (l := translateBlock t l) rfl hh
  rw [hl] at h₁ h₂
  rw [← rot_residue,hl] at h₁' h₂'
  dsimp only
  have hproj : (project a W).image (rot a t) = project a (W.image (translateBlock t)) := by
    convert! rot_project a t W using 1; congr!
  rw [hproj,h₁,h₂,h₁',h₂']
  exact ⟨translate_F₀ (M := A.J.M) P.odd (hc.adm n) t W l,
    translate_F₁ (M := A.J.M) P.odd (hc.adm n) t W l φ⟩

include hc hp ha in
omit [NeZero P.L] in
lemma factor_rot (n : ℕ) (t : Grid) {X : Finset (Site a)} (hX : X ∈ small a)
    {i : Site a} (hi : i ∈ X) :
    (actual a A g m n (shiftSmooth (offset t) φ)).factor (X.image (rot a t)) (rot a t i) =
      (actual a A g m n φ).factor X i := by
  obtain ⟨hu,hv⟩ := counter_rot hc ha hp n t hX hi
  rw [Slice.factor,hu,hv]; rfl

end
end ConformalPhi4.Volume
