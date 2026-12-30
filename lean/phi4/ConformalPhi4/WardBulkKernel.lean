import ConformalPhi4.WardSlopeMirror
import ConformalPhi4.WardBulkIterate

/-! The double insertion in the initial bulk tangent, before
multiplication by the background potential. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ContDiff ComplexConjugate
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical Projection Spatial
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000
variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (x y : X)
  (B : TraceBound σ hσ X) {h : ℝ} {g m c : ℝ}
  {w : E3 → ℝ} (hw : Continuous w)
  (hX : ∀ i ∈ X, i.lev = 0) (hh : 0 < h)
local notation "VX" => Field σ hσ X

def pairBody (w : E3 → ℝ) (g m c : ℝ) (z : E3 × E3) (φ : VX) : ℂ :=
  (w (z.1-z.2) : ℂ) * (Ward1.v1 g m c (fieldValue φ z.1) : ℂ) *
    (Ward1.v1 g m c (fieldValue φ z.2) : ℂ)

def onPair (w : E3 → ℝ) (g m c : ℝ) (z : E3 × E3) (φ : VX) :=
  if z ∈ tX X then pairBody w g m c z φ else 0

include hX in
lemma value_inside (φ : VX) {z : E3} (hz : z ∈ cb x.val) :
    fieldValue φ z = evaluate x z φ := by
  rw [fieldValue,sum_eq_single_of_mem x (mem_univ _),Set.indicator_of_mem hz]
  · rfl
  intro b _ hn
  exact Set.indicator_of_notMem (fun hb =>
    Set.disjoint_left.mp (FSp.cb_disj hX b.property x.property
      (fun h => hn (Subtype.ext h))) hb hz) _

include hX in
lemma body_on {z : E3 × E3} (hz : z.1 ∈ cb x.val) (ht : z.2 ∈ cb y.val) (φ : VX) :
    pairBody w g m c z φ = (w (z.1-z.2):ℂ) * slope x z.1 g m c φ * slope y z.2 g m c φ := by
  rw [pairBody,value_inside x hX φ hz,value_inside y hX φ ht]
  rfl

include hX B hw in
lemma pair_continuous (he : ∀ i ∈ X, i = x.val ∨ i = y.val)
    (j : ℕ) (hj : j ≤ 9) (φ : VX) :
    ContinuousOn (fun z => iteratedFDeriv ℝ j (onPair (hσ := hσ) (X := X) w g m c z) φ)
      (cb x.val ×ˢ cb y.val) := by
  let F : (ℝ × (VX →L[ℝ] ℝ) × (VX →L[ℝ] ℝ)) × VX → ℂ :=
    fun p => (p.1.1:ℂ) * (Ward1.v1 g m c (p.1.2.1 p.2) : ℂ) *
      (Ward1.v1 g m c (p.1.2.2 p.2) : ℂ)
  have hF : ContDiff ℝ 9 F := by
    have h : ContDiff ℝ 9 (Ward1.v1 g m c) := by unfold Ward1.v1; fun_prop
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
      (Complex.ofRealCLM.contDiff.comp (h.comp
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).clm_apply contDiff_snd)))).mul
      (Complex.ofRealCLM.contDiff.comp (h.comp
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).clm_apply contDiff_snd)))
  let Z := ↥(cb x.val ×ˢ cb y.val)
  let a (z : Z) : ↥(cube x.val.pos) := ⟨z.val.1,cb_sub_cube z.property.1⟩
  let b (z : Z) : ↥(cube y.val.pos) := ⟨z.val.2,cb_sub_cube z.property.2⟩
  have ha : Continuous a := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hb : Continuous b := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have ht : Continuous (fun z : Z =>
      (w (z.val.1-z.val.2),evalOn x B (a z),evalOn y B (b z))) :=
    (hw.comp ((continuous_fst.sub continuous_snd).comp continuous_subtype_val)).prodMk
      (((continuous_evalOn x B).comp ha).prodMk ((continuous_evalOn y B).comp hb))
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((parameter_jet hF j hj φ).comp ht).congr fun z => ?_
  have hz : z.val ∈ tX X := ⟨_,x.property,_,y.property,z.property.1,z.property.2,he⟩
  have heq : onPair (hσ := hσ) (X := X) w g m c z.val =
      fun ψ => F ((w (z.val.1-z.val.2),evalOn x B (a z),evalOn y B (b z)),ψ) := by
    funext ψ
    rw [onPair,if_pos hz,body_on x y hX z.property.1 z.property.2]
    rfl
  simp only [Set.domRestrict_apply,heq,Function.comp_apply]

lemma ae_piecewise {E : Type} [NormedAddCommGroup E] {F : E3 × E3 → E}
    (hf : ∀ x y : X, (∀ i ∈ X, i = x.val ∨ i = y.val) →
      ContinuousOn F (cb x.val ×ˢ cb y.val)) :
    AEStronglyMeasurable F (volume.restrict (tX X)) := by
  let s (x y : X) := if ∀ i ∈ X, i = x.val ∨ i = y.val then cb x.val ×ˢ cb y.val else ∅
  have hs : tX X ⊆ ⋃ x, ⋃ y, s x y := by
    rintro z ⟨x,hx,y,hy,h₁,h₂,he⟩
    refine Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Set.mem_iUnion.mpr ⟨⟨y,hy⟩,?_⟩⟩
    unfold s
    rw [if_pos he]
    exact ⟨h₁,h₂⟩
  refine AEStronglyMeasurable.mono_measure ?_ (Measure.restrict_mono hs le_rfl)
  simp only [aestronglyMeasurable_iUnion_iff]
  intro x y
  unfold s
  split
  · exact (hf x y ‹_›).aestronglyMeasurable ((cb_meas _).prod (cb_meas _))
  simp

include hX B hw in
theorem pair_measurable (j : ℕ) (hj : j ≤ 9) (φ : VX) :
    AEStronglyMeasurable (fun z => iteratedFDeriv ℝ j (onPair (hσ := hσ) (X := X) w g m c z) φ)
      (volume.restrict (tX X)) := by
  exact ae_piecewise (E := VX [×j]→L[ℝ] ℂ) (F := fun z =>
    iteratedFDeriv ℝ j (onPair (hσ := hσ) (X := X) w g m c z) φ)
    (fun x y he => pair_continuous x y B hw hX he j hj φ)

end
end ConformalPhi4.BMS.Wick
