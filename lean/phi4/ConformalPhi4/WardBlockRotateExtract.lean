import ConformalPhi4.WardBlockRotateWeight

/-! B11 commutes with relabeling the small-set factors. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp FluctuationLaw
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
local instance (priority := high) extractRotateEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L] {φ ψ : Sm} {t : Grid}

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  [NeZero P.L]
variable (hc : A.Critical g m) (ha : 29 ≤ a) (hp : φ ∈ periodicSet a)

lemma rot_site_product (t : Grid) (i : Site a) {f g : Finset (Site a) → ℂ}
    (h : ∀ Y ∈ small a, i ∈ Y → f (Y.image (rot a t)) = g Y) :
    (∏ Y ∈ (small a).filter (fun Y => rot a t i ∈ Y), f Y) =
      ∏ Y ∈ (small a).filter (fun Y => i ∈ Y), g Y := by
  have he := rot_filter t (small a) i
  rw [rot_small] at he
  rw [he,prod_image (image_injective (rot a t).injective).injOn]
  exact prod_congr rfl fun Y hY => h Y (mem_filter.mp hY).1 (mem_filter.mp hY).2

include hc ha hp in
omit [NeZero P.L] in
lemma vac_rot (n : ℕ) (t : Grid) (i : Site a) :
    (actual a A g m n (shiftSmooth (offset t) φ)).vac (rot a t i) =
      (actual a A g m n φ).vac i := by
  exact rot_site_product t i fun _ hY hi => congrArg Complex.exp (counter_rot hc ha hp n t hY hi).1

include hp in
lemma grouped_rot (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (t : Grid) (i : Site a) :
    (actual a A g m n (shiftSmooth (offset t) φ)).grouped (rot a t i) =
      (actual a A g m n φ).grouped i := by
  have he := Reindex.units_image (q := parent a P.L) (q' := parent a P.L)
    (rot a t).injective (rot_parent t) univ {i}
  rw [image_singleton] at he
  erw [rot_univ] at he
  simp only [Reblock.units,mem_singleton] at he
  unfold Slice.grouped Extraction.wt
  erw [he,prod_image (rot _ (stretch P.L t)).injective.injOn]
  exact prod_congr rfl fun y _ => v_rot hp _ _ _ _ _ _

include hc hp ha in
lemma new_rot (n : ℕ) (t : Grid) (i : Site a) :
    let S := actual a A g m n φ
    let S' := actual a A g m n (shiftSmooth (offset t) φ)
    newW S'.grouped S'.factor (small a) (rot a t i) =
      newW S.grouped S.factor (small a) i := by
  intro S S'
  unfold newW
  exact congrArg₂ (· * ·) (grouped_rot hp A g m n t i)
    (rot_site_product t i fun _ hY hi => factor_rot hc ha hp n t hY hi)

lemma rot_extract {T T' : Site a → ℂ} {K K' : Pol a ℂ}
    {F F' : Finset (Site a) → Site a → ℂ}
    (t : Grid) (X : Finset (Site a))
    (ht : ∀ i, T' (rot a t i) = T i)
    (hk : ∀ Y, K' (Y.image (rot a t)) = K Y)
    (hf : ∀ Y ∈ small a, ∀ i ∈ Y, F' (Y.image (rot a t)) (rot a t i) = F Y i)
    (hn : ∀ i, newW T' F' (small a) (rot a t i) = newW T F (small a) i) :
    extr Adj univ T' K' F' (fun W i => (F' W i)⁻¹) (small a) (X.image (rot a t)) =
      extr Adj univ T K F (fun W i => (F W i)⁻¹) (small a) X := by
  let U := (small a).filter (· ⊆ X)
  have he : (small a).filter (· ⊆ X.image (rot a t)) = U.image (image (rot a t)) := by
    conv_lhs => rw [← rot_small a t,filter_image]
    exact congrArg _ (filter_congr fun Y _ => rot_sub t Y X)
  rw [Reindex.restrict_extract (subset_univ _),Reindex.restrict_extract (subset_univ _)]
  erw [he]
  erw [Reindex.extract_image (rot a t).injective (fun i _ j _ => rot_adj t i j)
    (fun Y hY => (mem_filter.mp hY).2)]
  exact Reindex.extract_congr (fun i _ => ht i) (fun i _ => hn i) (fun Y _ => hk Y)
    (fun Y hY _ hi => hf Y (mem_filter.mp hY).1 _ hi)
    (fun Y hY _ hi => congrArg (·⁻¹) (hf Y (mem_filter.mp hY).1 _ hi))

end
end ConformalPhi4.Volume
