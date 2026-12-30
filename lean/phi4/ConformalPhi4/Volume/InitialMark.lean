import ConformalPhi4.Volume.FourCorners

/-! An anchored finite-norm mark is read on the unique anchored lift.
Only winding sets have to be discarded at initialization. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Cluster Classical

variable {a : ℕ} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε κ : ℝ} {A : D.Dynamics P ε} {k : Family A} {j : E3 → ℝ}
  {B : Finset Blk} {y : Blk} {X : Finset (Site a)} {f : Site a → Grid}

def RootedAt (y : Blk) (X : Finset (Site a)) (f : Site a → Grid) :=
  Lift X f ∧ (residue a y ∈ X → f (residue a y) = y.pos)

def AnchoredEq (A : D.Dynamics P ε) (w : Activities a) (k : Data A) (y : Blk) :=
  ∀ (X : Finset (Site a)) (f : Site a → Grid), RootedAt y X f →
    ∀ φ ∈ periodicSet a, w X φ = evalData A k (X.image (block 0 ∘ f)) φ

def initialMark (a : ℕ) (A : D.Dynamics P ε) (k : Data A) (y : Blk) : Activities a :=
  fun X => if h : Conn Adj X ∧ residue a y ∈ X ∧ ∃ f, RootedAt y X f then
    evalData A k (X.image (block 0 ∘ h.2.2.choose)) else 0

theorem initialMark_at (a : ℕ) (A : D.Dynamics P ε) (k : Data A) (y : Blk) :
    At (residue a y) (initialMark a A k y) := by
  intro X hx
  rw [initialMark,dif_neg (fun h => hx h.2.1)]

theorem initialMark_anchor (a : ℕ) (hk : Input A κ B k) (y : Blk) {X : Finset (Site a)}
    (hx : initialMark a A (values k) y X ≠ 0) : project a B ⊆ X := by
  unfold initialMark at hx
  split at hx
  case isFalse => exact (hx rfl).elim
  case isTrue h =>
    have hm : B ⊆ X.image (block 0 ∘ h.2.2.choose) := by
      by_contra hh
      exact hx (funext fun _ => hk.2.1.2.1 _ hh _)
    exact (image_subset_image (f := fun b : Blk => reduce a b.pos) hm).trans
      (h.2.2.choose_spec.1.project_blocks 0).subset

theorem initialMark_eq (ha : 3 ≤ a) (hk : Input A κ B k) (hy : y ∈ B) :
    AnchoredEq A (initialMark a A (values k) y) (values k) y := by
  intro X f hf φ _
  rw [initialMark]
  split
  case isTrue h =>
    have hh := h.2.2.choose_spec
    have he := hh.1.unique ha hf.1 h.1 h.2.1 ((hh.2 h.2.1).trans (hf.2 h.2.1).symm)
    exact congrArg (fun Z => evalData A (values k) Z φ)
      (image_congr fun _ hx => congrArg (block 0) (he hx))
  case isFalse hn =>
    by_cases hc : Conn Adj X
    · refine (hk.2.1.2.1 _ ?_ _).symm
      intro hb
      have ht := mem_image_of_mem (residue a) (hb hy)
      exact hn ⟨hc,(hf.1.project_blocks 0).subset ht,⟨f,hf⟩⟩
    refine (hk.2.1.1 _ ?_ _).symm
    intro hp
    exact hc ((hf.1.project_blocks 0) ▸ projected_conn P.odd.pos hp)

theorem initialMark_local (a : ℕ) (hk : Input A κ B k) (y : Blk) :
    Local (initialMark a A (values k) y) := by
  rw [local_iff]
  intro X
  rw [initialMark]
  split
  case isFalse => exact measurable_const
  case isTrue h =>
    have hl := h.2.2.choose_spec.1
    have hm := local_activity (hk.2.1.2.2 (X.image (block 0 ∘ h.2.2.choose)))
      (S := region 1 X) (by
        intro b hb z hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        refine ⟨_,(hl.sectionOn i hi).symm ▸ hi,fun j => ?_⟩
        simp only [Nat.cast_one,one_mul]
        exact mem_cube.mp (cb_sub_cube hz) j) 0
    simp only [zero_add] at hm
    exact hm

theorem initialMark_controlled [NeZero a] (hk : Input A κ B k) (y : Blk) :
    Controlled κ (initialMark a A (values k) y) := by
  refine ⟨initialMark_local a hk y,fun X => ?_⟩
  rw [initialMark]
  split
  case isFalse => exact Growth.zero _ _
  case isTrue h =>
    have hf := h.2.2.choose_spec.1
    let Y := X.image (block 0 ∘ h.2.2.choose)
    have hn := le_polymerNorm P.odd.pos (by norm_num : (0:ℝ) ≤ 0)
      (hf.polymer h.1 P.odd.pos 0) (fun V => fieldNorm A.S.rg.h κ (values k V))
    let b := large A 0 0 κ (values k)
    have hb : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hk.2.2.1
    refine ⟨b.toReal,ENNReal.toReal_nonneg,fun φ hp => ?_⟩
    rw [reg_lift hp hf]
    exact value_fieldNorm ENNReal.toReal_nonneg
      (show fieldNorm A.S.rg.h κ (values k Y) ≤ ENNReal.ofReal b.toReal by rw [hb]; exact hn) _

end
end ConformalPhi4.Volume
