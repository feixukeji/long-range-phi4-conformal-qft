import ConformalPhi4.WardMirrorGeometry

/-! Reflection of Sobolev fields is expressed as a relation. Only the
matched blocks are compared. This avoids choosing representatives in L². -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Mirror
noncomputable section
open Flow Flow.FC Tiling Cluster Polymer Reblock Extraction Step Classical
set_option maxHeartbeats 700000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {i : Fin 3}

@[simp] lemma invol (i : Fin 3) (x : E3) : reflectE i (reflectE i x) = x := by
  ext j; by_cases h : j = i <;> simp [h]

lemma smul (i : Fin 3) (c : ℝ) (x : E3) : reflectE i (c • x) = c • reflectE i x := by
  ext j; by_cases h : j = i <;> simp [h]

lemma sub (i : Fin 3) (x y : E3) : reflectE i (x-y) = reflectE i x - reflectE i y := by
  ext j; by_cases h : j = i <;> simp [h] <;> ring

theorem preserves (i : Fin 3) : MeasurePreserving (reflectE i) := by
  apply volume_preserving_pi (f := fun j t => if j = i then -(t : ℝ) else t)
  intro j
  by_cases h : j = i
  · simpa only [if_pos h] using Measure.measurePreserving_neg (volume : Measure ℝ)
  · simp only [if_neg h]
    exact MeasurePreserving.id (volume : Measure ℝ)

def equiv (i : Fin 3) : E3 ≃ᵐ E3 where
  toFun := reflectE i
  invFun := reflectE i
  left_inv := invol i
  right_inv := invol i
  measurable_toFun := (preserves i).measurable
  measurable_invFun := (preserves i).measurable

theorem interior (i : Fin 3) (x : Blk) :
    reflectE i ⁻¹' cubeInterior x = cubeInterior (reflectBlock i x) := by
  ext z
  simp only [cubeInterior, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
    reflectE_apply, reflectBlock]
  refine forall_congr' fun j => ?_
  by_cases hj : j = i
  · simp only [if_pos hj, Int.cast_neg]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · simp [hj]

theorem preserves_cb (i : Fin 3) (x y : Blk) (he : y = reflectBlock i x) :
    MeasurePreserving (reflectE i) (volume.restrict (cb y)) (volume.restrict (cb x)) := by
  rw [he,← restrict_cubeInterior,← restrict_cubeInterior,← interior i x]
  exact (preserves i).restrict_preimage (cubeInterior_open x).measurableSet

theorem integral_cb (i : Fin 3) (x y : Blk) (he : y = reflectBlock i x) (f : E3 → ℂ) :
    (∫ r in cb x, f r) = ∫ r in cb y, f (reflectE i r) := by
  rw [← (preserves_cb i x y he).map_eq]
  exact integral_map_equiv (equiv i) _

theorem integral_noise {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} (M : FluctuationLaw D)
    (i : Fin 3) (f : Sm → ℂ) :
    (∫ ζ, f ζ ∂M.P) = ∫ ζ, f (reflectSmooth i ζ) ∂M.P := by
  have hm := M.measurePreserving_reflectSmooth i
  have ht (ζ) : reflectSmooth i (reflectSmooth i ζ) = ζ := by ext x; simp
  let E : Sm ≃ᵐ Sm := ⟨⟨reflectSmooth i,reflectSmooth i,ht,ht⟩,hm.measurable,hm.measurable⟩
  nth_rw 1 [← hm.map_eq]
  exact integral_map_equiv E _

def Rel (i : Fin 3) (φ : Field σ hσ X) (ψ : Field σ hσ Y) : Prop :=
  ∀ (x : X) (y : Y), y.val = reflectBlock i x.val → ∀ a : {a // a ∈ mi σ},
    ((ψ.val.ofLp y).ofLp a : E3 → ℝ) =ᵐ[volume.restrict (cb y.val)]
      fun z => (-1 : ℝ)^a.val i * (φ.val.ofLp x).ofLp a (reflectE i z)

namespace Rel
variable {φ : Field σ hσ X} {ψ : Field σ hσ Y}

theorem related (h : Rel i φ ψ) :
    RelatedFields (reflectBlock i) (reflectE i) (fun a => (-1:ℝ)^a i) φ ψ :=
  fun x hx a => h x ⟨_,hx⟩ rfl a

theorem smooth (i : Fin 3) (X Y : Finset Blk) (ζ : Sm) :
    Rel i (restrictSmooth σ hσ X ζ) (restrictSmooth σ hσ Y (reflectSmooth i ζ)) := by
  intro x y he a
  refine (smoothL2_ae y.val (pa a.val (reflectSmooth i ζ))).trans ?_
  rw [pa_reflectSmooth]
  exact (((preserves_cb i _ _ he).quasiMeasurePreserving.ae_eq
    (smoothL2_ae x.val (pa a.val ζ))).const_smul ((-1:ℝ)^a.val i)).symm

theorem restrict {W : Finset Blk} (h : Rel i φ ψ) (hx : Z ⊆ X) (hy : W ⊆ Y) :
    Rel i (restrictField hx φ) (restrictField hy ψ) :=
  fun z w he a => h ⟨_,hx z.property⟩ ⟨_,hy w.property⟩ he a

theorem add {φ' : Field σ hσ X} {ψ' : Field σ hσ Y}
    (h : Rel i φ ψ) (h' : Rel i φ' ψ') : Rel i (φ+φ') (ψ+ψ') := by
  intro x y he a
  let u := (ψ.val.ofLp y).ofLp a
  let v := (ψ'.val.ofLp y).ofLp a
  let s := (φ.val.ofLp x).ofLp a
  let t := (φ'.val.ofLp x).ofLp a
  change (u+v : BlockL2 y.val) =ᵐ[volume.restrict (cb y.val)]
    fun z => (-1:ℝ)^a.val i * (s+t : BlockL2 x.val) (reflectE i z)
  filter_upwards [Lp.coeFn_add u v,(preserves_cb i _ _ he).quasiMeasurePreserving.ae_eq
    (Lp.coeFn_add s t),h x y he a,h' x y he a] with z hz hz' hu hv
  simp only [Function.comp_apply] at hz'
  rw [hz,hz']
  simp only [Pi.add_apply,mul_add,u,v,s,t,hu,hv]

lemma shrink_coord (ho : Odd L) (d : ℝ) (h : ∀ x ∈ Z, up (L := L) x ∈ X)
    (z : Z) (a : {a // a ∈ mi σ}) :
    (((shrinkField ho d h φ).val.ofLp z).ofLp a : E3 → ℝ) =ᵐ[volume.restrict (cb z.val)]
      fun r => (L:ℝ)^(-d-order a.val) *
        (φ.val.ofLp ⟨_,h z.val z.property⟩).ofLp a ((L:ℝ)⁻¹ • r) := by
  let u := (φ.val.ofLp ⟨_,h z.val z.property⟩).ofLp a
  exact (Lp.coeFn_smul _ (shrinkL2 ho z.val u)).trans
    ((shrinkL2_ae ho z.val u).const_smul ((L:ℝ)^(-d-order a.val)))

theorem shrink {W : Finset Blk} (h : Rel i φ ψ) (ho : Odd L) (d : ℝ)
    (hx : ∀ x ∈ Z, up (L := L) x ∈ X) (hy : ∀ x ∈ W, up (L := L) x ∈ Y) :
    Rel i (shrinkField ho d hx φ) (shrinkField ho d hy ψ) := by
  intro z w he a
  have hu : up (L := L) w.val = reflectBlock i (up (L := L) z.val) := by rw [he,parent ho]
  have hr := h ⟨_,hx _ z.property⟩ ⟨_,hy _ w.property⟩ hu a
  filter_upwards [shrink_coord (φ := ψ) ho d hy w a,
    (preserves_cb i _ _ he).quasiMeasurePreserving.ae_eq (shrink_coord (φ := φ) ho d hx z a),
    (shrink_qmp ho w.val).ae_eq hr] with r h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂ h₃
  rw [h₁,h₂,h₃,smul,mul_left_comm]

theorem trace (h : Rel i φ ψ) (x : X) (y : Y) (he : y.val = reflectBlock i x.val)
    (a : {a // a ∈ mi 2}) :
    fieldTrace ψ y a =ᵐ[volume.restrict (cb y.val)]
      fun z => (-1:ℝ)^a.val i * fieldTrace φ x a (reflectE i z) := by
  let b : {a // a ∈ mi σ} := ⟨a.val,mem_mi.mpr ((mem_mi.mp a.property).trans hσ)⟩
  exact ((fieldHasTraces ψ).1 y a).2.trans ((h x y he b).trans
    (((preserves_cb i _ _ he).quasiMeasurePreserving.ae_eq
      ((fieldHasTraces φ).1 x a).2).const_smul ((-1:ℝ)^a.val i)).symm)

end Rel
end
end ConformalPhi4.BMS.Mirror
