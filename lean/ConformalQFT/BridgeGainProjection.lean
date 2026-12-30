import ConformalQFT.BridgeGainBranch

/-! Distribute the zero-field projection among the small fine sets.
On each contributing set, restoring the occupied sites gives the full
weight of the central coarse block, pointwise in the external field. -/
namespace ConformalQFT.Lattice.Bridge.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Supported At children parent down)
open Mesh.Quotient.Gain (avg avg_zero coeff parents central subset_children fibre)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local instance high] Bridge.siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a] [NeZero P.L]
  {W : Activities (a*P.L)} {Y : Finset (Volume.Site (a*P.L))} {γ : Measure Sm}

def residual (γ : Measure Sm) {n : ℕ} (Y : Finset (Volume.Site n)) (u : Sm → ℂ) (φ : Sm) :=
  avg γ u φ - coeff γ Y u * tilde A J y Y φ

def piece (γ : Measure Sm) (W : Activities (a*P.L)) (Y : Finset (Volume.Site (a*P.L))) :=
  branch A J y (parents a P.L Y) Y (residual A J y γ Y (W Y))

lemma piece_zero (h : W Y = 0) (γ : Measure Sm) : piece A J y γ W Y = 0 := by
  funext φ
  simp [piece,branch,residual,coeff,avg,h]

lemma coeff_center (hs : Supported W) (ha : At 0 W)
    (hne : coeff γ Y (W Y) ≠ 0) : parents a P.L Y = {0} := by
  have hw : W Y ≠ 0 := by
    intro h
    exact hne (by simp [coeff,avg,h])
  have h8 : Y.card ≤ 8 := by_contra fun h => hne (if_neg h)
  exact central P.L180 (by_contra fun h => hw (hs Y h))
    (by_contra fun h => hw (ha Y h)) h8

lemma fill (hc : parents a P.L Y = {0}) (φ : Sm) :
    tilde A J y Y (down P.L ε φ) * freePart A J y {0} Y φ =
      principalUnit A J y a {0} φ := by
  have hy := subset_children Y
  rw [hc] at hy
  have he : children P.L ({0} : Finset (Volume.Site a)) =
      univ.filter fun i => parent a P.L i = 0 := by
    simp only [children,mem_singleton]
  rw [principalUnit,if_pos rfl,Volume.Slice.grouped,Extraction.wt,← he,freePart,mul_comm]
  exact prod_sdiff (f := (portion A J y a φ).v) hy

lemma piece_eq (hs : Supported W) (ha : At 0 W) (γ : Measure Sm) (X : Finset (Volume.Site a))
    (he : parents a P.L Y = X) (φ : Sm) :
    piece A J y γ W Y φ =
      avg γ (W Y) (down P.L ε φ) * freePart A J y X Y φ -
      coeff γ Y (W Y) * principalUnit A J y a X φ := by
  subst X
  unfold piece branch residual
  rw [sub_mul,mul_assoc (coeff ..)]
  by_cases h : coeff γ Y (W Y) = 0
  · rw [h,zero_mul,zero_mul]
  have hc := coeff_center hs ha h
  rw [hc,fill A J y hc]

lemma project_sum (γ : Measure Sm) (W : Activities (a*P.L)) :
    projectValue (P := P) (a := a) γ W = ∑ Y, coeff γ Y (W Y) := by
  rw [projectValue,sum_filter]
  simp only [coeff,avg_zero]

theorem split (hw : Supported W) (h0 : At 0 W) (γ : Measure Sm)
    (X : Finset (Volume.Site a)) (φ : Sm) :
    (principal A J y γ W - projectValue (P := P) (a := a) γ W • principalUnit A J y a) X φ =
      ∑ Y ∈ fibre a P.L X, piece A J y γ W Y φ := by
  have he : ∑ Y ∈ fibre a P.L X, coeff γ Y (W Y) * principalUnit A J y a X φ =
      projectValue (P := P) (a := a) γ W * principalUnit A J y a X φ := by
    rw [project_sum,Finset.sum_mul]
    refine sum_subset (subset_univ _) fun Y _ hy => ?_
    by_cases hc : coeff γ Y (W Y) = 0
    · exact mul_eq_zero_of_left hc _
    have hX : X ≠ {0} := fun h => hy
      (mem_filter.mpr ⟨mem_univ _,(coeff_center hw h0 hc).trans h.symm⟩)
    rw [principalUnit,if_neg hX,mul_zero]
  symm
  refine (sum_congr rfl (fun Y hy =>
    piece_eq A J y (Y := Y) hw h0 γ X (mem_filter.mp hy).2 φ)).trans ?_
  rw [sum_sub_distrib]
  exact congrArg (fun z => principal A J y γ W X φ - z) he

end
end ConformalQFT.Lattice.Bridge.Gain
