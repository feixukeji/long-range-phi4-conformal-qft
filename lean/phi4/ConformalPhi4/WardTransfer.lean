import ConformalPhi4.WardMarkedLinear

/-! §3.1. Package the marked and principal coefficients in the same normed space. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Tiling Flow Flow.FC Classical

variable {σ L : ℕ} {hσ : 2 ≤ σ} {y : Blk} {h t κ : ℝ}

def parentMark (L : ℕ) (y : Blk) := blockAtLayer 0 (up (L := L) y)

theorem Anchored.transfer (hl : 1 ≤ L) (F : RemainderData σ hσ)
    (hr : ∀ X, IsPoly L 1 X → Regular (F X))
    (ho : ∀ X, IsPoly L 1 X → up (L := L) y ∉ X → ∀ φ, F X φ = 0)
    {p : ℝ} (hp : 0 ≤ p) {B C : ℝ≥0∞} (hb : B ≠ ⊤) (hc : C ≠ ⊤)
    (hf : globalFieldNorm L 1 p h κ F ≤ B) (hz : globalZeroNorm L 1 p t F ≤ C) :
    ∃ w : anchoredSpace σ hσ L h t κ (parentMark L y),
      w.val = relabelRemainder L 0 1 F ∧
      ENNReal.ofReal (size w) ≤ B ∧ ENNReal.ofReal (starNorm w) ≤ C := by
  have hs (X) (hx : IsPoly L 1 X) : ContDiff ℝ 9 (F X) := (hr X hx).fixed.smooth 0
  let f := relabelRemainder L 0 1 F
  have hf' : globalFieldNorm L 0 0 h κ f ≤ B := by
    unfold f
    rw [relabelRemainder_globalFieldNorm hl _ _ _ hs]
    exact (polymerNorm_weight_mono (L := L) (i := 1) hp (fun X => fieldNorm h κ (F X))).trans hf
  have hz' : globalZeroNorm L 0 0 t f ≤ C := by
    unfold f
    rw [relabelRemainder_globalZeroNorm hl _ _ hs]
    exact (polymerNorm_weight_mono (L := L) (i := 1) hp (fun X => zeroFieldNorm t (F X))).trans hz
  have hu : Anchored L h t κ (parentMark L y) f := by
    refine ⟨relabelRemainder_supported _,?_,?_,ne_top_of_le_ne_top hb hf',
      ne_top_of_le_ne_top hc hz'⟩
    · intro X hx φ
      unfold f relabelRemainder
      split_ifs with hX
      · refine ho _ (isPoly_blockAtLayer hl hX) ?_ _
        intro hm
        apply hx
        have hi := mem_image_of_mem (blockAtLayer 0) hm
        rwa [image_blockAtLayer_image hX.2] at hi
      · rfl
    · intro X
      by_cases hx : IsPoly L 0 X
      · exact relabelRemainder_regular hl hr X hx
      rw [show f X = fun _ => 0 from funext (relabelRemainder_supported F X hx)]
      exact Regular.const _
  let w : anchoredSpace σ hσ L h t κ (parentMark L y) := ⟨f,hu⟩
  exact ⟨w,rfl,(size_eq w).trans_le hf',(star_eq w).trans_le hz'⟩

theorem StepLine.bare_off {hL : Odd L} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
    {M : FluctuationLaw D} {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X}
    (T : StepLine M hL u K w y) (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0)
    (Z) (hz : IsPoly L 1 Z) (hn : up (L := L) y ∉ Z) (φ : Field σ hσ Z) :
    T.bare Z φ = 0 := by
  rw [T.bare_formula hy hz]
  apply sum_eq_zero
  intro X hx
  obtain ⟨_,hX,he⟩ := mem_filter.mp hx
  exact False.elim (hn (he ▸ mem_image_of_mem _ hX))

end
end ConformalPhi4.BMS

namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open Tiling BMS
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk}

abbrev V (A : D.Dynamics P ε) (y : Blk) :=
  ↥(anchoredSpace A.S.rg.σ A.S.rg.hσ P.L A.S.rg.h A.S.rg.t P.κ y)

def representative (A : D.Dynamics P ε) (v : A.V y) : Family A :=
  fun X => ((Anchored.spec v).regular X).choose

theorem rep_eq (v : A.V y) : (fun X => (A.representative v X).toFun) = v.val :=
  funext fun X => ((Anchored.spec v).regular X).choose_spec

theorem rep_field (v : A.V y) (X) :
    fieldNorm A.S.rg.h P.κ (A.representative v X) ≠ ⊤ := by
  rw [congrFun (rep_eq v) X]
  have h := Anchored.spec v
  by_cases hx : IsPoly P.L 0 X
  · exact ne_top_of_le_ne_top h.field
      (le_polymerNorm P.odd.pos le_rfl hx (fun X => fieldNorm A.S.rg.h P.κ (v.val X)))
  rw [show v.val X = fun _ => 0 from funext (h.support _ hx)]
  simp [fieldNorm]

theorem rep_anchor (v : A.V y) (X) (hx : y ∉ X) (φ) : A.representative v X φ = 0 := by
  have h := congrFun (rep_eq v) X
  exact (congrFun h φ).trans ((Anchored.spec v).anchor X hx φ)

def mixInput (A : D.Dynamics P ε) (v : A.V y) : ℝ :=
  Anchored.starNorm v + P.starCost * ε^(9/4:ℝ) * Anchored.size v

set_option maxHeartbeats 1100000 in
theorem mix_eq (v : A.V y) :
    ENNReal.ofReal (A.mixInput v) = starSize A 0 (A.representative v) +
      ENNReal.ofReal (P.starCost * ε^(9/4:ℝ)) * fieldSize A 0 (A.representative v) := by
  have h : 0 ≤ P.starCost * ε^(9/4:ℝ) := by
    have := P.cp
    have := N.hi_pos
    have := A.S.small.range.1
    unfold Plan.starCost; positivity
  unfold mixInput fieldSize starSize
  rw [rep_eq,ENNReal.ofReal_add (apply_nonneg Anchored.starNorm v) (mul_nonneg h (apply_nonneg Anchored.size v)),
    ENNReal.ofReal_mul h,Anchored.star_eq,Anchored.size_eq]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
