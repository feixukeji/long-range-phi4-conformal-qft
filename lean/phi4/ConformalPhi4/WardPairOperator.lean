import ConformalPhi4.WardPairCombination
import ConformalPhi4.WardSourceReal

/-! The bilinear merge between the actual anchored spaces. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg

open BMS.Projection
variable {x : Blk} {j : E3 → ℝ} {t d : ℝ}
  {U : PairPlan P} (R : U.Ready D ε) (H : A.Critical g m)
  (hx : x.lev = 0) (hy : y.lev = 0) (hj : Ward1.BC j) (ht : mass j ≤ t)
  (hd : d = 0 ∨ BlockGap (cover P.L {x}) (cover P.L {y}) d)
open BMS.Reality
open scoped ComplexConjugate

lemma rep_input (hx : x.lev = 0) (v : A.V x) : Input A P.κ {x} (A.representative v) := by
  have h := Anchored.spec v
  have he : values (A.representative v) = v.val := rep_eq v
  rw [Input,he]
  exact ⟨Wick.single_poly P.L hx,⟨h.support,fun X hn =>
    h.anchor X (mt singleton_subset_iff.mpr hn),h.regular⟩,h.field,h.star⟩

include H in
lemma merge_real {v w : Data A} (hv : RealData v) (hw : RealData w) (n : ℕ) (j : E3 → ℝ) :
    RealData (merge A g m n j v w) := by
  intro X φ
  simp only [merge,Pi.add_apply,Pi.sub_apply,map_add,map_sub]
  rw [corner_real H hv hw (map_one _) (map_one _) n j,
    corner_real H hv hw (map_one _) (map_zero _) n j,
    corner_real H hv hw (map_zero _) (map_one _) n j,
    corner_real H hv hw (map_zero _) (map_zero _) n j]

structure MergeMap (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ)
    (x y : Blk) (a : ℝ) where
  map : A.V x →ₗ[ℝ] A.V y →ₗ[ℝ] A.V (parentMark P.L x)
  formula : ∀ v w, (map v w).val = toFineLayer P.L (merge A g m n j v.val w.val)
  field : ∀ v w, Anchored.size (map v w) ≤ a * Anchored.size v * Anchored.size w
  mixed : ∀ v w, A.combined (map v w) ≤ a * Anchored.size v * A.combined w

include H in
lemma MergeMap.real {a : ℝ} (F : MergeMap A g m n j x y a) (v : A.V x) (w : A.V y)
    (hv : RealData v.val) (hw : RealData w.val) : RealData (F.map v w).val := by
  rw [F.formula,rename_apply]
  exact (merge_real H hv hw n j).relabel

namespace PairPlan

include R H hx hy hj ht hd in
lemma Ready.element (n : ℕ) (v : A.V x) (w : A.V y) :
    let a := U.cost t * (2:ℝ)^(-d/2)
    ∃ u : A.V (parentMark P.L x), u.val = toFineLayer P.L (merge A g m n j v.val w.val) ∧
      Anchored.size u ≤ a * Anchored.size v * Anchored.size w ∧
      A.combined u ≤ a * Anchored.size v * A.combined w := by
  intro a
  have hp : 0 ≤ a := mul_nonneg (U.cost_pos t).le (by positivity)
  have hv := rep_input hx v
  have hw := rep_input hy w
  have hr := R.at_roots H hv hw hj ht n (mem_singleton_self _) (mem_singleton_self _)
  have hh := R.distance_bound H hv hw hj ht n (by norm_num : (0:ℝ) ≤ 10) hd
  have hv' : values (A.representative v) = v.val := rep_eq v
  have hw' : values (A.representative w) = w.val := rep_eq w
  rw [hv',hw'] at hr hh
  obtain ⟨_,hoff,_,hreg,_⟩ := hr
  obtain ⟨hf,hm⟩ := hh
  have hf' : large A 1 0 P.κ (merge A g m n j v.val w.val) ≤
      ENNReal.ofReal (a * Anchored.size v * Anchored.size w) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hp (apply_nonneg _ _)),ENNReal.ofReal_mul hp,
      Anchored.size_eq,Anchored.size_eq]
    exact hf
  have hm' : Volume.mixed A 1 P.κ (merge A g m n j v.val w.val) ≤
      ENNReal.ofReal (a * Anchored.size v * A.combined w) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hp (apply_nonneg _ _)),ENNReal.ofReal_mul hp,
      Anchored.size_eq,combined_eq]
    exact hm
  obtain ⟨u,hu,hf'',_⟩ := Anchored.transfer P.odd.pos (merge A g m n j v.val w.val)
    (fun X _ => hreg X) (fun X _ => hoff X) le_rfl ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    hf' ((le_max_left _ _).trans hm')
  have hu' : u.val = toFineLayer P.L _ := hu
  have ha := mul_nonneg hp (apply_nonneg Anchored.size v)
  exact ⟨u,hu,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha (apply_nonneg _ _))).mp hf'',
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha (combined_nn w))).mp
      ((transferred hu').2.trans_le hm')⟩

include R H hx hy hj ht hd in
theorem Ready.operator (n : ℕ) :
    Nonempty (MergeMap A g m n j x y (U.cost t * (2:ℝ)^(-d/2))) := by
  choose f he hf hm using R.element H hx hy hj ht hd n
  have h₁ (a b : ℝ) (u v : A.V x) (w : A.V y) :
      f (a • u+b • v) w = a • f u w + b • f v w := by
    apply Subtype.ext
    change (f _ _).val = a • (f _ _).val + b • (f _ _).val
    rw [he,he,he,(R.linear H hx hy hj n u v w a b).1,map_add,map_smul,map_smul]
  have h₂ (a b : ℝ) (u : A.V x) (v w : A.V y) :
      f u (a • v+b • w) = a • f u v + b • f u w := by
    apply Subtype.ext
    change (f _ _).val = a • (f _ _).val + b • (f _ _).val
    rw [he,he,he,(R.linear H hy hx hj n v w u a b).2,map_add,map_smul,map_smul]
  let F (u : A.V x) : A.V y →ₗ[ℝ] A.V (parentMark P.L x) :=
    { toFun := f u
      map_add' := fun v w => by simpa using h₂ 1 1 u v w
      map_smul' := fun c v => by simpa using h₂ c 0 u v v }
  let G : A.V x →ₗ[ℝ] A.V y →ₗ[ℝ] A.V (parentMark P.L x) :=
    { toFun := F
      map_add' := fun u v => LinearMap.ext fun w => by
        change f (u+v) w = f u w + f v w
        simpa using h₁ 1 1 u v w
      map_smul' := fun c u => LinearMap.ext fun w => by
        change f (c • u) w = c • f u w
        simpa using h₁ c 0 u u w }
  exact ⟨⟨G,he,hf,hm⟩⟩

end PairPlan
end
end ConformalPhi4.Volume
