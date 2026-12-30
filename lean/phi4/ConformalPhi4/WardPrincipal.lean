import ConformalPhi4.WardAutonomousRest

/-! Identification of the principal sum without any ordinary activity or vacuum factor. -/

open MeasureTheory Finset
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Reblock Polymer Cluster Extraction Classical

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk} {Z : Finset Blk}
  {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X}

def principalSum (L : ℕ) (y : Blk) (μ : Measure Sm) (g m : ℂ) (ct : ℝ)
    (w : ∀ X, Activity σ hσ X) (Z : Finset Blk) (ψ : Field σ hσ (kids L Z)) : ℂ :=
  ∑ X ∈ (kids L Z).powerset.filter (fun X => y ∈ X ∧ X.image (up (L := L)) = Z),
    (∫ ζ, readSub w X (restrictSmooth σ hσ _ ζ + ψ) ∂μ) *
      ∏ l ∈ kids L Z \ X, singleWeight g m ct l ψ

private theorem units_kids (ho : Odd L) (hz : IsPoly L 1 Z) :
    units (up (L := L)) (kids L (nb Z)) Z = kids L Z := by
  ext x
  rw [units,mem_filter,mem_kids ho (i := 0) (nb_lev hz.2),mem_kids ho (i := 0) hz.2]
  exact ⟨And.right,fun h => ⟨self_nb _ h,h⟩⟩

set_option maxHeartbeats 700000 in
private theorem single_sum (ho : Odd L) (hz : IsPoly L 1 Z)
    (μ : Measure Sm) (v : Blk → ℂ) (k : Finset Blk → Sm → ℂ) (hk : ∀ X, y ∉ X → k X = 0) :
    𝒮 (up (L := L)) (Tch L) (Tch L) (kids L (nb Z)) (fun a => ∫ ζ, a ζ ∂μ)
      v k (fun _ => 0) Z =
      ∑ X ∈ (kids L Z).powerset.filter (fun X => y ∈ X ∧ X.image (up (L := L)) = Z),
        (∫ ζ, k X ζ ∂μ) * ∏ l ∈ kids L Z \ X, v l := by
  let q := up (L := L)
  let Λ := kids L (nb Z)
  let idx := (kids L Z).powerset.filter (fun X => y ∈ X ∧ X.image q = Z)
  let s := fun X => ({Sum.inl X} : Finset (Finset Blk ⊕ Blk))
  let a := wgt q (Tch L) Λ (fun f : Sm → ℂ => ∫ ζ, f ζ ∂μ) v k (fun _ => 0)
  have hs (X) : supp (cl q) (s X) = X.image q := by unfold s; rw [supp,singleton_biUnion]; rfl
  have he (X) (hx : X ∈ idx) : a (s X) = (∫ ζ, k X ζ ∂μ) * ∏ l ∈ kids L Z \ X, v l := by
    have hl : (s X).toLeft = {X} := by ext; simp [s]
    have hr : (s X).toRight = ∅ := by ext; simp [s]
    have hC : Ok (Tch L) (s X) := by
      rw [Ok,hr,hl]
      exact ⟨fun _ h _ h' hn => False.elim
        (hn ((mem_singleton.mp h).trans (mem_singleton.mp h').symm)),disjoint_empty_left _⟩
    have hu : occ (s X) = X := by rw [occ,hl,hr,union_empty,U,singleton_biUnion]; rfl
    unfold a
    rw [wgt,if_pos hC,hu,hl,hr,hs,(mem_filter.mp hx).2.2,
      prod_empty,prod_singleton,mul_one]
    unfold q Λ
    rw [units_kids ho hz]; rfl
  have heq : (∑ C ∈ idx.image s, a C) = ∑ X ∈ idx, (∫ ζ, k X ζ ∂μ) * ∏ l ∈ kids L Z \ X, v l := by
    rw [sum_image (fun _ _ _ _ h => Sum.inl.inj (singleton_injective h))]
    exact sum_congr rfl he
  rw [← heq,𝒮,Extraction.act]
  symm
  refine sum_subset ?_ ?_
  · intro C hC
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hC
    obtain ⟨hx,hy,hz'⟩ := mem_filter.mp hX
    have hm : X ∈ polys Λ := mem_polys.mpr ⟨fun x hm => by
      apply (mem_kids ho (i := 0) (nb_lev hz.2)).mpr
      exact self_nb _ ((mem_kids ho (i := 0) hz.2).mp (mem_powerset.mp hx hm)),⟨_,hy⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr
      (inl_mem_disjSum.mpr hm)),Step.conn_singleton _ _⟩,(hs X).trans hz'⟩
  intro C hC hn
  obtain ⟨h₁,hZ⟩ := mem_filter.mp hC
  obtain ⟨h₂,hc⟩ := mem_filter.mp h₁
  unfold a wgt
  split_ifs with h
  swap
  · rfl
  by_cases hr : C.toRight.Nonempty
  · obtain ⟨i,hi⟩ := hr
    rw [prod_eq_zero hi rfl,mul_zero]
    simp
  by_cases hl : ∃ X ∈ C.toLeft, y ∉ X
  · obtain ⟨X,hX,hx⟩ := hl
    rw [prod_eq_zero hX (hk X hx),zero_mul]
    simp
  push Not at hl
  exfalso
  obtain ⟨X|i,hX⟩ := hc.1
  swap
  · exact hr ⟨_,mem_toRight.mpr hX⟩
  have he' : s X = C := by
    symm
    refine eq_singleton_iff_unique_mem.mpr ⟨hX,fun b hb => ?_⟩
    rcases b with W|i
    · by_contra hw
      exact h.1 W (mem_toLeft.mpr hb) X (mem_toLeft.mpr hX)
        (fun e => hw (congrArg Sum.inl e)) y (hl _ (mem_toLeft.mpr hb))
          y (hl _ (mem_toLeft.mpr hX)) (tch_refl ho.pos y)
    · exact False.elim (hr ⟨_,mem_toRight.mpr hb⟩)
  have hx : X.image q = Z := (hs X).symm.trans ((congrArg (supp (cl q)) he').trans hZ)
  refine hn (mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_powerset.mpr ?_,hl _ (mem_toLeft.mpr hX),hx⟩,he'⟩)
  intro x hxm
  exact (mem_kids ho (i := 0) hz.2).mpr (hx ▸ mem_image_of_mem q hxm)


/-- In fine coordinates the principal term averages only w, and all uncovered
fine blocks retain the tilde potential. -/
theorem StepLine.bare_formula (T : StepLine M hL u K w y) (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0)
    (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    T.bare Z φ =
      principalSum L y M.P u.g u.m (ctAt L e D.cov) w Z
        (shrinkField hL (scalingDimension e) (X := kids L Z)
          (fun _ h => (mem_kids hL (i := 0) hz.2).mp h) φ) := by
  rw [bare,T.stretch_eq hz]
  have he (X) (ψ : Field σ hσ (kids L Z)) : readSub (paint K w 0 1) X ψ = readSub w X ψ := by
    unfold readSub; split
    · simp [paint,Activity.add,Activity.smul]
    · rfl
  unfold stretchFine
  simp only [he,zero_mul]
  apply single_sum hL hz
  intro X hx
  funext ζ
  unfold readSub
  split
  · exact hy X hx _
  · rfl

end
end ConformalPhi4.BMS
