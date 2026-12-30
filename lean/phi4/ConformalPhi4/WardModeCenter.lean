import ConformalPhi4.WardModeCancellation
import ConformalPhi4.WardWickGlobal
import ConformalPhi4.WardEvenRows

/-! The center and the finite set of all possible one-block contributions. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open Spatial FSp
variable (ho : Odd L) (hl : 180 ≤ L) (P : RemainderData σ hσ) (e : ℝ) (D : Cov) (g m : ℂ)
local notation "up₀" => up (L := L) Δ₀
local notation "Z₀" => ({up₀} : Finset Blk)

lemma origin_cube : (0 : E3) ∈ cube Δ₀.pos := by
  constructor <;> intro i <;> norm_num [Δ₀]

include ho in
lemma origin_parent : up₀ = blockAtLayer 1 Δ₀ := by
  refine Blk.ext rfl ?_
  funext i
  have he := Mirror.parent ho i Δ₀
  rw [Mirror.reflect_origin] at he
  have hi := congrArg (fun x => x.pos i) he
  simp only [reflectBlock,if_true] at hi
  change (up₀).pos i = 0
  omega

include ho in
lemma origin_center : Centered true L Δ₀ := by
  intro _ i
  rw [origin_parent ho]
  simp [blockAtLayer,Δ₀]

include ho hl in
theorem center_up (hx : X ∈ sm L Δ₀) :
    ∀ a ∈ X, up (L := L) a ∈ Z₀ := by
  obtain ⟨hX,h8,h₀⟩ := (mem_sm_iff (l := Δ₀) (X := X) ho.pos).mp hx
  intro a ha
  exact mem_singleton.mpr (up_mid ho hl hX.2 hX.1 h8 h₀ (origin_center ho rfl) ha)

include ho hl in
theorem center_cover (hx : X ∈ sm L Δ₀) : X.image (up (L := L)) = Z₀ := by
  have ht := ((mem_sm_iff (l := Δ₀) (X := X) ho.pos).mp hx).2.2
  exact Subset.antisymm (image_subset_iff.mpr (center_up ho hl hx))
    (singleton_subset_iff.mpr (mem_image_of_mem _ ht))

include ho hl in
lemma center_fibre :
    (legalFibre L Δ₀ Z₀).filter (fun X => X.card ≤ 8) = sm L Δ₀ := by
  ext X
  simp only [legalFibre,markFibre,mem_filter,mem_powerset]
  constructor
  · rintro ⟨⟨⟨_,h₀,_⟩,hx⟩,h8⟩
    exact (mem_sm_iff (l := Δ₀) (X := X) ho.pos).mpr ⟨hx,h8,h₀⟩
  · intro hx
    obtain ⟨hX,h8,h₀⟩ := (mem_sm_iff (l := Δ₀) (X := X) ho.pos).mp hx
    have hz : IsPoly L 1 Z₀ := Wick.single_poly L rfl
    refine ⟨⟨⟨?_,h₀,center_cover ho hl hx⟩,hX⟩,h8⟩
    exact fun a ha => (mem_kids ho (i := 0) hz.2).mpr (center_up ho hl hx _ ha)

include hl in
theorem center_off (hn : Z ≠ Z₀) : row ho e D g m Δ₀ P Z = fun _ => 0 := by
  funext φ
  rw [row]
  split_ifs
  · refine sum_eq_zero fun X hx => ?_
    obtain ⟨h₁,hX⟩ := mem_filter.mp hx
    obtain ⟨_,h₀,he⟩ := mem_filter.mp h₁
    have h8 : ¬ X.card ≤ 8 := fun h =>
      hn (he.symm.trans (center_cover ho hl ((mem_sm_iff (l := Δ₀) (X := X) ho.pos).mpr ⟨hX,h,h₀⟩)))
    rw [removed,if_neg h8]
  · rfl

include hl in
theorem center_row (φ : Field σ hσ Z₀) :
    row ho e D g m Δ₀ P Z₀ φ = ∑ X ∈ sm L Δ₀, removed ho e D g m P Z₀ X φ := by
  rw [row,if_pos (Wick.single_poly L (y := up₀) (i := 1) rfl),← center_fibre ho hl]
  exact (sum_filter_of_ne (by
    intro X _ hh; by_contra hX
    exact hh (by rw [removed,if_neg hX]))).symm

end
end ConformalPhi4.BMS.Projection
