import ConformalPhi4.WardMirrorJet
import ConformalPhi4.WardMirrorPotential

/-! The reflection sign of a mixed coefficient cancels the sign
of the corresponding first trace. The vacuum is unchanged. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Mirror
noncomputable section
open Flow Flow.FC Tiling Cluster Polymer Reblock Extraction Step Classical
set_option maxHeartbeats 700000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {i : Fin 3}

lemma filter_parent (ho : Odd L) (i : Fin 3) (X : Finset Blk) (l : Blk) :
    (mirror i X).filter (fun x => up (L := L) x = reflectBlock i l) =
      mirror i (X.filter fun x => up (L := L) x = l) := by
  unfold mirror
  rw [filter_image]
  congr 1
  exact filter_congr fun x _ => by rw [parent ho,(inj i).eq_iff]

lemma JetRule.polynomial {a b : Fin 6 → ℂ} (h : JetRule i a b)
    (x : ℝ) (v w : Fin 3 → ℝ) (hw : ∀ j, w j = if j = i then -v j else v j) :
    extractionPolynomial b x w = extractionPolynomial a x v := by
  obtain ⟨h₀,h₁,h₅,hm⟩ := h
  rw [extractionPolynomial,extractionPolynomial,h₀,h₁,h₅]
  refine congrArg (· + a 5) (congrArg (_ + ·) (sum_congr rfl fun j _ => ?_))
  rw [hm,hw]
  split_ifs <;> simp

variable {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {a : Finset Blk → Fin 6 → ℂ} (ho : Odd L) (i : Fin 3)
  (ha : ∀ X, IsPoly L 0 X → JetRule i (a X) (a (mirror i X)))

include ho ha in
theorem F₀_eq (D : CovarianceData K₁ σ L e) (d : ℝ) (g : ℂ) (W : Finset Blk) (l : Blk) :
    extractF₀ L d D.cov g (mirror i W) (reflectBlock i l) a = extractF₀ L d D.cov g W l a := by
  rw [extractF₀,extractF₀,section_integral D,clos_map ho,sum_image (injX i).injOn]
  refine congrArg (_ + ·) (sum_congr rfl fun X hx => ?_)
  obtain ⟨h₀,h₁,h₅,_⟩ := ha X (mem_filter.mp hx).2.1
  rw [filter_parent ho,sum_image (inj i).injOn]
  simp only [wickConstant,h₀,h₁,h₅]

variable {l : Blk} {φ : Field σ hσ {l}} {ψ : Field σ hσ {reflectBlock i l}}

include ho ha in
theorem extractR_eq (h : Rel i φ ψ) (d : ℝ) (W : Finset Blk) :
    localExtractR L d (mirror i W) a ψ = localExtractR L d W a φ := by
  rw [localExtractR,localExtractR,clos_map ho,sum_image (injX i).injOn]
  refine sum_congr rfl fun X hx => ?_
  have hj := ha X (mem_filter.mp hx).2.1
  rw [filter_parent ho,sum_image (inj i).injOn]
  refine sum_congr rfl fun x hm => ?_
  have he : up (L := L) (reflectBlock i x) = reflectBlock i l := by
    rw [parent ho,(mem_filter.mp hm).2]
  have ht : Measure.QuasiMeasurePreserving (fun z : E3 => (L:ℝ)⁻¹ • z)
      (volume.restrict (cb (reflectBlock i x))) (volume.restrict (cb (reflectBlock i l))) := by
    rw [← he]; exact shrink_qmp ho _
  rw [integral_cb i x (reflectBlock i x) rfl]
  apply integral_congr_ae
  have hp := ae_all_iff.mpr (fun j => ht.ae_eq (h.partial_eq j))
  filter_upwards [ht.ae_eq h.block,hp] with r hr hr'
  simp only [Function.comp_apply,smul] at hr hr'
  rw [hr]
  refine hj.polynomial _ _ _ (fun j => ?_)
  rw [hr' j]
  split <;> simp

include ho ha in
theorem F₁_eq (D : CovarianceData K₁ σ L e) (h : Rel i φ ψ) (d : ℝ) (g : ℂ) (W : Finset Blk) :
    extractF₁ L d D.cov g (mirror i W) a ψ = extractF₁ L d D.cov g W a φ := by
  rw [extractF₁,extractF₁,F₀_eq ho i ha D,extractR_eq ho i ha h,Rel.extractQ_eq D h]

end
end ConformalPhi4.BMS.Mirror
