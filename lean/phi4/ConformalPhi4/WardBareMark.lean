import ConformalPhi4.WardDoubleDisk

/-! At zero ordinary amplitude, only an isolated mark contributes. -/
open Finset Filter MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Reblock Polymer Classical

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk} {Z : Finset Blk}
  {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X}

lemma lonely {C : Finset (Finset Blk ⊕ Blk)} (hC : C.Nonempty) (ho : Ok (Tch L) C)
    (hl : 0 < L) (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0)
    (ψ : Field σ hσ Z) (z : ℂ) :
    (∏ X ∈ C.toLeft, readSub (paint K w 0 z) X ψ) * (∏ _l ∈ C.toRight, (0:ℂ)) =
    z * ((∏ X ∈ C.toLeft, readSub (paint K w 0 1) X ψ) * (∏ _l ∈ C.toRight, (0:ℂ))) := by
  by_cases hr : C.toRight.Nonempty
  · simp [zero_pow (card_pos.mpr hr).ne']
  have hne : C.toLeft.Nonempty := by
    obtain ⟨i|l,hi⟩ := hC
    · exact ⟨i,mem_toLeft.mpr hi⟩
    · exact False.elim (hr ⟨l,mem_toRight.mpr hi⟩)
  have he (X : Finset Blk) (a : ℂ) :
      readSub (paint K w 0 a) X ψ = a * readSub w X ψ := by
    unfold readSub
    split
    · simp [paint,Activity.add,Activity.smul]
    · ring
  simp_rw [he]
  by_cases h : ∀ X ∈ C.toLeft, y ∈ X
  · obtain ⟨X,hX⟩ := hne
    have hs : C.toLeft = {X} := eq_singleton_iff_unique_mem.mpr ⟨hX,fun Y hY =>
      by_contra fun hn => ho.1 Y hY X hX hn y (h Y hY) y (h X hX) (tch_refl hl _)⟩
    rw [hs,prod_singleton,prod_singleton,one_mul,mul_assoc]
  · push Not at h
    obtain ⟨X,hX,hx⟩ := h
    have hv : readSub w X ψ = 0 := by unfold readSub; split; exact hy _ hx _; rfl
    rw [prod_eq_zero hX (by rw [hv,mul_zero]),prod_eq_zero hX (by rw [hv,mul_zero])]
    ring

namespace StepLine
variable (T : StepLine M hL u K w y)

def bare := T.stretch 0 1
def attached : RemainderData σ hσ := (fun X => (T.J 1 X).toFun) - (fun X => (T.J 0 X).toFun) - T.bare

theorem stretch_zero (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) (z : ℂ) (hz : IsPoly L 1 Z)
    (φ : Field σ hσ Z) : T.stretch 0 z Z φ = z * T.bare Z φ := by
  rw [bare,T.stretch_eq hz,T.stretch_eq hz]
  unfold stretchFine 𝒮 Extraction.act
  rw [mul_sum]
  refine sum_congr rfl fun C hC => ?_
  have hn := (mem_filter.mp (mem_filter.mp hC).1).2.1
  unfold wgt
  split_ifs with ho
  · rw [← mul_assoc,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun ζ => ?_
    simp only [Pi.mul_apply,Finset.prod_apply,zero_mul]
    exact lonely hn ho hL.pos hy _ _
  · rw [mul_zero]

theorem stretch_cross (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) (z : ℂ)
    (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    T.stretch 1 z Z φ - T.stretch 0 z Z φ - (T.stretch 1 0 Z φ - T.stretch 0 0 Z φ) =
      z * T.attached Z φ := by
  have he : T.J z Z φ = (1-z) * T.J 0 Z φ + z * T.J 1 Z φ := by
    by_cases hc : up (L := L) y ∈ Z
    · exact (T.affine z Z φ).1 hc
    obtain ⟨h,h'⟩ := (T.affine z Z φ).2 hc
    rw [← h,← h']; ring
  rw [T.stretch_one,T.stretch_one,T.stretch_zero hy z hz,T.stretch_zero hy 0 hz]
  simp only [attached,Pi.sub_apply]
  rw [he]; ring

theorem stretch_diff (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) :
    (T.stretch 1 1 - T.stretch 0 1) - (T.stretch 1 0 - T.stretch 0 0) = T.attached := by
  funext X φ
  by_cases hx : IsPoly L 1 X
  · simpa only [one_mul,Pi.sub_apply] using T.stretch_cross hy 1 hx φ
  · have hz (τ z : ℂ) : T.stretch τ z X φ = 0 :=
      fluctuationFor_supported _ _ _ _ _ _ _ _ _ X hx φ
    have hj (z) : T.J z X φ = 0 := T.support _ _ hx _
    simp only [attached,bare,Pi.sub_apply,hz,hj,sub_zero]


lemma stretch_affine (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) (z : ℂ)
    (X) (hx : IsPoly L 1 X) (φ : Field σ hσ X) :
    T.stretch 1 z X φ - T.stretch 0 z X φ - (T.stretch 1 0 X φ - T.stretch 0 0 X φ) =
      z * (T.stretch 1 1 X φ - T.stretch 0 1 X φ - (T.stretch 1 0 X φ - T.stretch 0 0 X φ)) := by
  rw [T.stretch_cross hy z hx,T.stretch_cross hy 1 hx,one_mul]

end StepLine
end
end ConformalPhi4.BMS
