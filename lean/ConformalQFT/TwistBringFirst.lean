import ConformalQFT.TwistBringTerm
import ConformalQFT.TwistBringAnchor

/-! Singleton families in the response. A difference block alone has
zero insertion, and the polymer singleton keeps the noise weight. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Cluster Polymer Extraction Reblock
open Volume (Adj At Supported parent Activities Pol inNoise down)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance meshPotential
attribute [local instance high] bringEq

variable {a : ℕ} [NeZero a] (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ)
    (γ : Measure Sm) (V : Activities (a*S.L)) {W : Activities (a*S.L)}
    {i : Volume.Site (a*S.L)} (hw : At i W) (j : Sm → ℂ) (φ : Sm)

lemma right_zero (x : Volume.Site (a*S.L)) :
    contribution S g m k γ (selectAt i V W) (hitWeight i j) φ {Sum.inr x} = 0 := by
  have he : ({Sum.inr x} : Family (a*S.L)).toLeft = ∅ := by ext; simp
  simp [contribution,integrand,hitWeight,he,U]

include hw in
lemma left_single (Y : Finset (Volume.Site (a*S.L))) :
    contribution S g m k γ (selectAt i V W) (hitWeight i j) φ {Sum.inl Y} =
      (∫ ζ, j ζ * W Y (down S.L S.ε φ + ζ) ∂γ) *
        Gain.freePart S g m k (Y.image (parent a S.L)) Y φ := by
  let D : Family (a*S.L) := {Sum.inl Y}
  have hl : D.toLeft = {Y} := by ext; simp [D]
  have hr : D.toRight = ∅ := by ext; simp [D]
  have ho : Ok Adj D := by
    rw [Ok,hl,hr]
    refine ⟨fun _ hx _ hy hne => ?_,disjoint_empty_left _⟩
    exact (hne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  have he : footprint a S.L D = Y.image (parent a S.L) := by
    rw [footprint,supp,show D = {Sum.inl Y} by rfl,singleton_biUnion]
    rfl
  have hu : U D.toLeft = Y := by rw [hl,U,singleton_biUnion]; rfl
  have hc : occ D = Y := by rw [occ,hu,hr,union_empty]
  have hj : integrand S g m k (selectAt i V W) (hitWeight i j) D φ =
      fun ζ => j ζ * W Y (down S.L S.ε φ + ζ) := by
    funext ζ
    rw [integrand,hitWeight,hu,factors,hl,hr,prod_empty,mul_one,prod_singleton,inNoise,selectAt]
    by_cases h : i ∈ Y
    · rw [if_pos h,if_pos h]
    rw [if_neg h,Pi.zero_apply,zero_mul,hw Y h,Pi.zero_apply,mul_zero]
  rw [contribution,if_pos ho,he,hc,hj]

lemma first_left {L : ℕ} [NeZero L] (G : Family (a*L) → ℂ)
    (hz : ∀ x, G {Sum.inr x} = 0) (X : Finset (Volume.Site a)) :
    first (cl (parent a L)) (objects _) G X =
      ∑ Y ∈ (polys univ).filter (fun Y => Y.image (parent a L) = X), G {Sum.inl Y} := by
  simp only [first,objects,sum_filter,sum_disjSum,hz,ite_self,sum_const_zero,add_zero]
  refine sum_congr rfl fun Y _ => ?_
  unfold cl
  simp only [Sum.elim_inl]
  congr!

variable {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)

include hw in
theorem first_direct (ha : Odd a) (hsup : Supported W) (X : Finset (Volume.Site a)) :
    first (cl (parent a S.L)) (objects _)
      (contribution S g m k (shell hs S k ha) (selectAt i V W) (hitWeight i j) φ) X =
      direct hs S g m k ha j W X φ := by
  rw [first_left _ (right_zero S g m k _ V j φ),direct]
  let H := fun Y => (∫ ζ, j ζ * W Y (down S.L S.ε φ + ζ) ∂shell hs S k ha) *
    Gain.freePart S g m k X Y φ
  let s := (polys (univ : Finset (Volume.Site (a*S.L)))).filter (fun Y => Y.image (parent a S.L) = X)
  refine Eq.trans (b := ∑ Y ∈ s, H Y) (sum_congr rfl ?_) ?_
  · intro Y hy
    rw [left_single S g m k _ V hw j φ Y,(mem_filter.mp hy).2]
  let t := (univ : Finset (Finset (Volume.Site (a*S.L)))).filter (fun Y => Y.image (parent a S.L) = X)
  have hst : s ⊆ t := filter_subset_filter _ (subset_univ _)
  refine Eq.trans (b := ∑ Y ∈ t, H Y) (sum_subset hst ?_) ?_
  · intro Y hy hn
    have h : ¬ Conn Adj Y := fun hh =>
      hn (mem_filter.mpr ⟨mem_polys.mpr ⟨subset_univ _,hh.1⟩,(mem_filter.mp hy).2⟩)
    simp [H,hsup Y h]
  unfold H t Gain.freePart
  congr!

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
