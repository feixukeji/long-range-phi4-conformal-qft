import ConformalQFT.TwistGainBranch
import ConformalQFT.TwistGainGeometry

/-! Subtract the projected scalar times the tilde weight on the occupied
set. Multiplication by the complementary weight restores the full
central-block weight exactly. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Activities Supported At along children parent down)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
attribute [local instance high] siteEq
attribute [local irreducible] System.run Shell.covariance meshPotential

variable {a : ℕ} [NeZero a] {S : System} [NeZero S.L] {g m x A w : ℝ} {k : ℕ}
    {W : Activities (a*S.L)} {Y : Finset (Volume.Site (a*S.L))}
    {γ : Measure Sm} {u : Sm → ℂ}

def coeff (γ : Measure Sm) {N : ℕ} (Y : Finset (Volume.Site N)) (u : Sm → ℂ) :=
  if Y.card ≤ 8 then avg γ u 0 else 0

def residual (γ : Measure Sm) (S : System) (g m : ℝ) (k : ℕ)
    {N : ℕ} (Y : Finset (Volume.Site N)) (u : Sm → ℂ) (φ : Sm) :=
  avg γ u φ - coeff γ Y u * tilde S g m k Y φ

def piece (γ : Measure Sm) (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ)
    (W : Activities (a*S.L)) (Y : Finset (Volume.Site (a*S.L))) :=
  branch S g m k (parents a S.L Y) Y (residual γ S g m k Y (W Y))

omit [NeZero a] [NeZero S.L] in
lemma avg_zero (γ : Measure Sm) (u : Sm → ℂ) : avg γ u 0 = ∫ ζ, u ζ ∂γ := by
  simp only [avg,zero_add]

lemma piece_zero (h : W Y = 0) (γ : Measure Sm) (g m : ℝ) (k : ℕ) :
    piece γ S g m k W Y = 0 := by
  funext φ
  simp [piece,branch,residual,coeff,avg,h]

lemma coeff_center (hl : 180 ≤ S.L) (hs : Supported W) (ha : At 0 W)
    (hne : coeff γ Y (W Y) ≠ 0) : parents a S.L Y = {0} := by
  have hw : W Y ≠ 0 := by
    intro h
    exact hne (by simp [coeff,avg,h])
  have h8 : Y.card ≤ 8 := by_contra fun h => hne (if_neg h)
  exact central hl (by_contra fun h => hw (hs Y h))
    (by_contra fun h => hw (ha Y h)) h8

lemma fill (g m : ℝ) (k : ℕ) (hc : parents a S.L Y = {0}) (φ : Sm) :
    tilde S g m k Y (down S.L S.ε φ) * freePart S g m k {0} Y φ =
      principalUnit S g m k a {0} φ := by
  have hy := subset_children Y
  rw [hc] at hy
  have he : children S.L ({0} : Finset (Volume.Site a)) =
      univ.filter fun i => parent a S.L i = 0 := by
    simp only [children,mem_singleton]
  rw [principalUnit,if_pos rfl,Volume.Slice.grouped,Extraction.wt,← he,freePart]
  rw [mul_comm]
  exact prod_sdiff (f := (slice S g m k a φ).v) hy

lemma piece_eq (hl : 180 ≤ S.L) (hs : Supported W) (ha : At 0 W)
    (γ : Measure Sm) (g m : ℝ) (k : ℕ) (X : Finset (Volume.Site a))
    (he : parents a S.L Y = X) (φ : Sm) :
    piece γ S g m k W Y φ =
      avg γ (W Y) (down S.L S.ε φ) * freePart S g m k X Y φ -
      coeff γ Y (W Y) * principalUnit S g m k a X φ := by
  subst X
  unfold piece branch residual
  rw [sub_mul,mul_assoc (coeff ..)]
  by_cases h : coeff γ Y (W Y) = 0
  · rw [h,zero_mul,zero_mul]
  have hc := coeff_center hl hs ha h
  rw [hc,fill g m k hc]

def fibre (a L : ℕ) [NeZero a] [NeZero L] (X : Finset (Volume.Site a)) :=
  (univ : Finset (Finset (Volume.Site (a*L)))).filter fun Y => parents a L Y = X

variable {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)

lemma project_sum (S : System) [NeZero S.L] (k : ℕ) (ha : Odd a) (W : Activities (a*S.L)) :
    projectValue hs S k ha W = ∑ Y, coeff (shell hs S k ha) Y (W Y) := by
  rw [projectValue,sum_filter]
  simp only [coeff,avg_zero]

theorem split (hl : 180 ≤ S.L) (hw : Supported W) (h0 : At 0 W)
    (g m : ℝ) (k : ℕ) (ha : Odd a) (X : Finset (Volume.Site a)) (φ : Sm) :
    (principal hs S g m k ha W - projectValue hs S k ha W • principalUnit S g m k a) X φ =
      ∑ Y ∈ fibre a S.L X, piece (shell hs S k ha) S g m k W Y φ := by
  let γ := shell hs S k ha
  have he : ∑ Y ∈ fibre a S.L X, coeff γ Y (W Y) * principalUnit S g m k a X φ =
      projectValue hs S k ha W * principalUnit S g m k a X φ := by
    rw [project_sum,Finset.sum_mul]
    refine sum_subset (subset_univ _) fun Y _ hy => ?_
    by_cases hc : coeff γ Y (W Y) = 0
    · exact mul_eq_zero_of_left hc _
    have hX : X ≠ {0} := fun h => hy
      (mem_filter.mpr ⟨mem_univ _,(coeff_center hl hw h0 hc).trans h.symm⟩)
    rw [principalUnit,if_neg hX,mul_zero]
  symm
  refine (sum_congr rfl (fun Y hy =>
    piece_eq (Y := Y) hl hw h0 γ g m k X (mem_filter.mp hy).2 φ)).trans ?_
  rw [sum_sub_distrib]
  exact congrArg (fun z => principal hs S g m k ha W X φ - z) he

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
