import ConformalQFT.TwistBringTerm
import ConformalQFT.TwistBringAnchor

/-! Exact linearity at the anchor before averaging. The two integrals
are split only at twisted fields, where both are absolutely convergent. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Cluster Polymer Extraction Reblock
open Volume (Adj At Slice parent Activities Pol inNoise down)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance meshPotential
attribute [local instance high] bringEq

lemma split_product {n : ℕ} {i : Volume.Site n} (z : ℂ) (V W : Pol n ℂ) (hw : At i W)
    {B : Finset (Finset (Volume.Site n))} (hd : PW (Apart Adj) id B) :
    (∏ Y ∈ B, (V Y + z * W Y)) - ∏ Y ∈ B, V Y =
      (if i ∈ U B then z else 0) * ∏ Y ∈ B, (if i ∈ Y then W Y else V Y) := by
  have h₁ (Y) (hy : i ∉ Y) : V Y + z * W Y = V Y := by rw [hw _ hy,mul_zero,add_zero]
  rw [prod_difference (x := i) (F := fun Y => V Y + z * W Y) (G := V) hd h₁]
  by_cases hi : i ∈ U B
  · rw [if_pos hi,if_pos hi]
    obtain ⟨X,hX,hx⟩ := mem_U.mp hi
    have hm (Y) (hy : Y ∈ B.erase X) : i ∉ Y := fun h =>
      hd Y (mem_of_mem_erase hy) X hX (ne_of_mem_erase hy) i h i hx (Volume.adj_refl _)
    rw [← mul_prod_erase _ _ hX,← mul_prod_erase _ (fun Y => if i ∈ Y then W Y else V Y) hX,
      if_pos hx,if_pos hx,add_sub_cancel_left,mul_assoc]
    exact congrArg (fun t => z * (W X * t)) (prod_congr rfl fun Y hy => by rw [if_neg (hm Y hy),
      if_neg (hm Y hy)])
  rw [if_neg hi,if_neg hi,zero_mul]

variable {a : ℕ} [NeZero a] (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ)
    (γ : Measure Sm) (V : Activities (a*S.L)) {W : Activities (a*S.L)}
    {i : Volume.Site (a*S.L)} (hw : At i W) (j : Sm → ℂ) (φ : Sm)

omit [NeZero a] [NeZero S.L] in
include hw in
lemma integrand_split {D : Family (a*S.L)} (ho : Ok Adj D) :
    let F := inNoise (L := S.L) S.ε φ V + insertNoise S.L S.ε φ j W
    (∏ Y ∈ D.toLeft, F Y) * (∏ x ∈ D.toRight, (slice S g m k a φ).p x) =
      integrand S g m k V 1 D φ +
        integrand S g m k (selectAt i V W) (hitWeight i j) D φ := by
  intro F
  funext ζ
  let ψ := down S.L S.ε φ + ζ
  have ha : At i (fun Y => W Y ψ) := fun Y hy => congrFun (hw Y hy) ψ
  have he := split_product (j ζ) (fun Y => V Y ψ) (fun Y => W Y ψ) ha ho.1
  rw [sub_eq_iff_eq_add'] at he
  simp only [F,Pi.add_apply,Pi.mul_apply,Finset.prod_apply,integrand,Pi.one_apply,one_mul,
    factors,inNoise,insertNoise,hitWeight,selectAt,ite_apply,Pi.zero_apply]
  rw [he,add_mul,mul_assoc]

lemma ordinary_sum (X : Finset (Volume.Site a)) :
    Extraction.act Adj (cl (parent a S.L)) (objects _)
      (contribution S g m k γ V 1 φ) X =
    (slice S g m k a φ).integrated γ (inNoise (L := S.L) S.ε φ V) X := by
  unfold Slice.integrated 𝒮 Extraction.act
  refine sum_congr rfl fun D _ => ?_
  simp only [wgt,contribution,integrand,Pi.one_apply,one_mul,factors,Pi.mul_apply,Finset.prod_apply,
    footprint,Extraction.wt,units,Gain.freePart,Volume.children]
  congr!

include hw in
lemma response_sum
    (hi : ∀ D ⊆ objects (a*S.L), Ok Adj D → D.Nonempty →
      Integrable (integrand S g m k V 1 D φ) γ ∧
      Integrable (integrand S g m k (selectAt i V W) (hitWeight i j) D φ) γ)
    (X : Finset (Volume.Site a)) :
    Extraction.act Adj (cl (parent a S.L)) (objects _)
      (contribution S g m k γ (selectAt i V W) (hitWeight i j) φ) X =
    (slice S g m k a φ).integrated γ
      (inNoise (L := S.L) S.ε φ V + insertNoise S.L S.ε φ j W) X -
      (slice S g m k a φ).integrated γ (inNoise (L := S.L) S.ε φ V) X := by
  rw [← ordinary_sum S g m k γ V φ X]
  unfold Slice.integrated 𝒮 Extraction.act
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun D hD => ?_
  by_cases ho : Ok Adj D
  · obtain ⟨hs,ht⟩ := mem_filter.mp (mem_filter.mp hD).1
    obtain ⟨h₁,h₂⟩ := hi D (mem_powerset.mp hs) ho ht.1
    have he := integrand_split S g m k V hw j φ ho
    simp only [wgt,contribution,if_pos ho]
    rw [he,Pi.add_def,integral_add h₁ h₂,eq_sub_iff_add_eq,← add_mul,add_comm]
    unfold footprint Extraction.wt units Gain.freePart Volume.children
    congr!
  simp only [wgt,contribution,if_neg ho,sub_zero]

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
