import ConformalPhi4.WardSourcePure
import ConformalPhi4.WardNoiseMark
import ConformalPhi4.WardCenterBound

/-! The weighted linear step with the actual vacuum and extraction.
The witness of the background is fixed for the whole domain. -/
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
variable {S : SourcePlan P} (R : S.Ready D ε) (H : A.Critical g m)
  (T : StepLine A.J.M P.odd (A.input g m n) K k y)
  (hK : values K = A.bulkInput g m n)
  (hk : Input A (2*P.κ) B k) (hy : y ∈ B)
open BMS.Projection
variable (hy₀ : y.lev = 0) {r : Sm → ℝ} {b : ℝ} (hr : Noise A.J.M.P r b)
local notation "par" => parentMark P.L y

include hy₀ in
theorem source_input (v : A.V y) : Input A (2*P.κ) {y} (A.representative v) := by
  have h := Anchored.spec v
  have he : values (A.representative v) = v.val := rep_eq v
  apply Input.double (a := P.κ) _ (Or.inl rfl)
  rw [Input,he]
  exact ⟨Wick.single_poly P.L hy₀,⟨h.support,fun X hx =>
    h.anchor X (mt singleton_subset_iff.mpr hx),h.regular⟩,h.field,h.star⟩

structure NoiseMap (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (r : Sm → ℝ) where
  bulk : Family A
  background : values bulk = A.bulkInput g m n
  line (v : A.V y) : StepLine A.J.M P.odd (A.input g m n) bulk (A.representative v) y
  map : A.V y →ₗ[ℝ] A.V (parentMark P.L y)
  formula (v : A.V y) : (map v).val = toFineLayer P.L (response (line v) r)

namespace SourcePlan

include R H T hK hk hy hr in
lemma Ready.transfer :
    ∃ w : A.V par, w.val = toFineLayer P.L (response T r) := by
  obtain ⟨_,hoff,hreg,hf,ht⟩ := R.weighted H T hK hk hy hr
  have htfin : ENNReal.ofReal S.K₂ * mixedInput k P.L A.S.rg.h A.S.rg.t (2*P.κ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨hk.2.2.2,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.2.2.1⟩)
  obtain ⟨w,hw,_⟩ := Anchored.transfer P.odd.pos (response T r)
    (fun X _ => hreg X) (fun X _ => hoff X) (by norm_num : (0:ℝ) ≤ 10)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.2.2.1)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htfin) hf ht
  exact ⟨w,hw⟩

include R H hy₀ hr in
theorem Ready.operator (n : ℕ) : Nonempty (NoiseMap A g m n y r) := by
  obtain ⟨K,hK⟩ := H.represents n
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.orbit A
  obtain ⟨hs,hf,_⟩ := bulk_finite H R.small (K := K) hK
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hκ : 0 ≤ 2*P.κ := by linarith [P.κp]
  let hv (v : A.V y) := source_input hy₀ v
  let T (v : A.V y) :=
    (Q.stepLine (K := K) (w := A.representative v) (u := A.input g m n) hκ A.alpha_nonneg P.odd
      hd A.S.pos A.radius_pos (H.couplings R.small n) hs (hv v).2.1.1 hf (hv v).2.2.1
      ((hv v).off (mem_singleton_self y))).some
  choose f he using fun v => R.transfer H (T v) hK (hv v) (mem_singleton_self _) hr
  have hlin (v w : A.V y) (a b : ℝ) : f (a • v + b • w) = a • f v + b • f w := by
    let u := a • v + b • w
    have hc (X) (φ) : A.representative u X φ =
        (a:ℂ)*A.representative v X φ + (b:ℂ)*A.representative w X φ := by
      rw [congrFun (rep_eq u) X,congrFun (rep_eq v) X,congrFun (rep_eq w) X]
      simp only [u,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
        Complex.real_smul]
    have heq : response (T u) r = a • response (T v) r + b • response (T w) r := by
      funext X φ
      exact response_mark Q hκ A.alpha_nonneg A.radius_pos (T u) (H.couplings R.small n)
        Q' hr A.S.pos hs hf (T v) (T w) (hv v).2.1.1 (hv w).2.1.1 (rep_anchor v)
        (rep_anchor w) (hv v).2.2.1 (hv w).2.2.1 hc X φ
    apply Subtype.ext
    change (f u).val = a • (f v).val + b • (f w).val
    rw [he,he,he]
    refine (congrArg (toFineLayer P.L) heq).trans ?_
    rw [map_add,map_smul,map_smul]
    rfl
  exact ⟨⟨K,hK,T,{ toFun := f,
                    map_add' := fun v w => by simpa using hlin v w 1 1,
                    map_smul' := fun a v => by simpa using hlin v v a 0 },he⟩⟩

end SourcePlan
end
end ConformalPhi4.Volume
