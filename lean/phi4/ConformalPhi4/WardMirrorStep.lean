import ConformalPhi4.WardMirrorSums
import ConformalPhi4.WardMirrorKernel

/-! Covariance of the complex finite step with fixed extraction. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Mirror
noncomputable section
open Flow Flow.FC Tiling Cluster Polymer Reblock Extraction Step Classical
set_option maxHeartbeats 700000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {i : Fin 3}
variable {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}

theorem mirror_fluct (ho : Odd L) (i : Fin 3) (Λ : Finset Blk)
    {v v' : Blk → ℂ} {K K' : Finset Blk → Sm → ℂ} {P P' : Blk → Sm → ℂ}
    (hv : ∀ x, v' (reflectBlock i x) = v x)
    (hK : ∀ X ζ, K' (mirror i X) (reflectSmooth i ζ) = K X ζ)
    (hP : ∀ x ζ, P' (reflectBlock i x) (reflectSmooth i ζ) = P x ζ) (Z : Finset Blk) :
    fluctStep L M.P (mirror i Λ) v' K' P' (mirror i Z) = fluctStep L M.P Λ v K P Z := by
  unfold fluctStep
  rw [fluct_map ho,show v' ∘ reflectBlock i = v from funext hv]
  unfold 𝒮 Extraction.act
  refine sum_congr rfl fun S _ => ?_
  unfold wgt
  split_ifs
  · dsimp only
    rw [integral_noise M i]
    simp only [Pi.mul_apply,prod_apply,Function.comp_apply,hK,hP]
  · rfl

theorem mirror_finite (ho : Odd L) (i : Fin 3) (A : Finset Blk)
    {v v' E : Blk → ℂ} {K K' : Finset Blk → Sm → ℂ} {P P' : Blk → Sm → ℂ}
    {F F' : Finset Blk → Blk → ℂ}
    (hv : ∀ x, v' (reflectBlock i x) = v x)
    (hK : ∀ X ζ, K' (mirror i X) (reflectSmooth i ζ) = K X ζ)
    (hP : ∀ x ζ, P' (reflectBlock i x) (reflectSmooth i ζ) = P x ζ)
    (hF : ∀ W l, F' (mirror i W) (reflectBlock i l) = F W l)
    (hE : ∀ l, E (reflectBlock i l) = E l) (Z : Finset Blk) :
    finiteStep L M.P (mirror i A) v' K' P' F' E (mirror i Z) =
      finiteStep L M.P A v K P F E Z := by
  have hv' : blockedWeight L (mirror i (kids L A)) v' ∘ reflectBlock i =
      blockedWeight L (kids L A) v := by
    funext l
    simp only [Function.comp_apply,blockedWeight,mirror,filter_image]
    have hs : ((kids L A).filter fun x => up (L := L) (reflectBlock i x) = reflectBlock i l) =
        (kids L A).filter (fun x => up (L := L) x = l) :=
      filter_congr fun _ _ => by rw [parent ho,(inj i).eq_iff]
    rw [hs,map_wt,show v' ∘ reflectBlock i = v from funext hv]
  have hJ : fluctStep L M.P (mirror i (kids L A)) v' K' P' ∘ mirror i =
      fluctStep L M.P (kids L A) v K P := funext (mirror_fluct ho i _ hv hK hP)
  unfold finiteStep
  try dsimp only
  rw [kids_map ho,map_up ho,smA_map,extr_map,hv',hJ,prod_image (inj i).injOn]
  unfold pull
  simp only [Function.comp_def,hF,hE]

def Symmetric (i : Fin 3) (F : RemainderData σ hσ) : Prop :=
  ∀ X φ ψ, Rel i φ ψ → F (mirror i X) ψ = F X φ

theorem input (i : Fin 3) (u : StepInput σ hσ)
    (hs : SupportedOnPolymers L 0 u.R) (he : RemainderSymmetry L 0 u.R)
    (D : CovarianceData K₁ σ L e) : Symmetric i (stepInputK L 0 (D.C : E3 → ℝ) u) := by
  intro X φ ψ h
  have hr : u.R (mirror i X) ψ = u.R X φ := by
    by_cases hx : IsPoly L 0 X
    · exact he.reflection _ hx i _ _ h.related
    rw [hs X hx,hs _ (mt (poly i).mp hx)]
  rw [stepInputK,stepInputK,h.localQ_eq D,h.potential_eq,hr]

variable {φ : Field σ hσ Z} {ψ : Field σ hσ (mirror i Z)}

lemma mem_parent (ho : Odd L) (i : Fin 3) (x : Blk) (Z : Finset Blk) :
    up (L := L) (reflectBlock i x) ∈ mirror i Z ↔ up (L := L) x ∈ Z := by
  rw [parent ho,mem]

lemma Rel.match_potential {f : Field σ hσ X} {g : Field σ hσ Y} (h : Rel i f g)
    (he : Y = mirror i X) (a b : ℂ) (c : ℝ) :
    potential Set.univ a b c g = potential Set.univ a b c f := by
  subst Y; exact h.potential_eq _ _ _

theorem Rel.fine_weight (h : Rel i φ ψ) (ho : Odd L) (d : ℝ) (D : Cov) (g m : ℂ) (x : Blk) :
    fineWeight ho d D g m ψ (reflectBlock i x) = fineWeight ho d D g m φ x := by
  unfold fineWeight
  by_cases hx : up (L := L) x ∈ Z
  · have hx' := (mem_parent ho i x Z).mpr hx
    rw [dif_pos hx',dif_pos hx]
    exact congrArg (fun w => Complex.exp (-w)) ((h.shrink ho (scalingDimension d)
      (Z := {x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx)
      (W := {reflectBlock i x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx')).match_potential
        (image_singleton ..).symm _ _ _)
  · rw [dif_neg (mt (mem_parent ho i x Z).mp hx),dif_neg hx]

theorem Rel.fine_activity (h : Rel i φ ψ) (ho : Odd L) (d : ℝ)
    {K : ∀ X, Activity σ hσ X} (hk : Symmetric i (fun X => K X)) (X) (ζ : Sm) :
    fineActivity ho d K ψ (mirror i X) (reflectSmooth i ζ) = fineActivity ho d K φ X ζ := by
  unfold fineActivity
  have hu : (∀ x ∈ mirror i X, up (L := L) x ∈ mirror i Z) ↔ (∀ x ∈ X, up (L := L) x ∈ Z) := by
    constructor
    · intro hh x hx; exact (mem_parent ho i x Z).mp (hh _ (mem_image_of_mem _ hx))
    · intro hh l hl
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
      exact (mem_parent ho i x Z).mpr (hh _ hx)
  by_cases hx : ∀ x ∈ X, up (L := L) x ∈ Z
  · rw [dif_pos (hu.mpr hx),dif_pos hx]
    exact hk _ _ _ ((Rel.smooth i _ _ ζ).add (h.shrink ho _ hx (hu.mpr hx)))
  · rw [dif_neg (mt hu.mp hx),dif_neg hx]


theorem Rel.fine_difference (h : Rel i φ ψ) (ho : Odd L) (d : ℝ) (D : Cov)
    (g m : ℂ) (x : Blk) (ζ : Sm) :
    fineDifference ho d D g m ψ (reflectBlock i x) (reflectSmooth i ζ) =
      fineDifference ho d D g m φ x ζ := by
  unfold fineDifference
  by_cases hx : up (L := L) x ∈ Z
  · have hx' := (mem_parent ho i x Z).mpr hx
    rw [dif_pos hx',dif_pos hx,localP,localP]
    have hr := h.shrink ho (scalingDimension d)
      (Z := {x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx)
      (W := {reflectBlock i x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx')
    have he : {reflectBlock i x} = mirror i {x} := (image_singleton ..).symm
    rw [((Rel.smooth i _ _ ζ).add hr).match_potential he,hr.match_potential he]
  · rw [dif_neg (mt (mem_parent ho i x Z).mp hx),dif_neg hx]

end
end ConformalPhi4.BMS.Mirror
