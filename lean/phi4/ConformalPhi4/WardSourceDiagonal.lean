import ConformalPhi4.WardSourceReal
import ConformalPhi4.WardSourceUnit

/-! The diagonal parity blocks, taken together, are the weighted
linear map with the even part of the noise. -/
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
open FSp BMS.Reality Source FluctuationLaw
open scoped ComplexConjugate
variable {j : E3 → ℝ}
  (hnoise : Noise A.J.M.P (err A.J.M.P (smearSource j) 1) b)
  (E : NoiseMap A g m n y (err A.J.M.P (smearSource j) 1))
  (U : NoiseMap A g m n y (evenErr A.J.M.P (smearSource j)))
open Anchored
namespace NoiseMap

lemma even_value (v : A.V y) (X) (φ) :
    (even v).val X φ = (v.val X φ + v.val X (-φ))/2 := by
  rw [even_apply]
  simp only [Submodule.coe_smul_of_tower,Submodule.coe_add,Pi.smul_apply,Pi.add_apply,
    Complex.real_smul,flip_val]
  push_cast
  ring

lemma parity_even (v : A.V y) : Parity A 1 (even v).val := by
  intro X φ
  rw [even_value,even_value,neg_neg,one_mul,add_comm]

lemma parity_odd (v : A.V y) : Parity A (-1) (v-even v).val := by
  intro X φ
  simp only [Submodule.coe_sub,Pi.sub_apply,even_value,neg_neg]
  ring

include R H hy₀ hnoise E U in
theorem diagonal_at {s : ℂ} (hs : s = 1 ∨ s = -1) (v : A.V y) (hp : Parity A s v.val)
    (X) (φ) :
    ((E.map v).val X φ + s * (E.map v).val X (-φ))/2 = (U.map v).val X φ := by
  have hv : values (A.representative v) = v.val := rep_eq v
  have hpart := R.part_eq H (U.line v) U.background (source_input hy₀ v)
    (mem_singleton_self _) hnoise hs (hv.symm ▸ hp)
  rw [hv] at hpart
  let f := oneMark A g m n j v.val - oneMark A g m n 0 v.val
  have hf : flipData (toFineLayer P.L f) = toFineLayer P.L (flipData f) :=
    flip_relabel (i := 1) (fun _ _ _ => rfl) P.odd.pos
  rw [E.difference R H hy₀ hnoise,U.formula,← hpart]
  change ((toFineLayer P.L f) X φ + s * flipData (toFineLayer P.L f) X φ)/2 =
    toFineLayer P.L (part A s f) X φ
  rw [hf,rename_apply,rename_apply,rename_apply]
  simp only [relabelRemainder]
  split_ifs
  · rfl
  · simp

include R H hy₀ hnoise E U in
theorem diagonal (v : A.V y) :
    even (E.map (even v)) +
      (E.map (v-even v) - even (E.map (v-even v))) = U.map v := by
  have h₁ := diagonal_at R H hy₀ hnoise E U (Or.inl rfl) _ (parity_even v)
  have h₂ := diagonal_at R H hy₀ hnoise E U (Or.inr rfl) _ (parity_odd v)
  have he : U.map v = U.map (even v) + U.map (v-even v) := by rw [← map_add,add_sub_cancel]
  rw [he]
  apply Subtype.ext
  funext X φ
  simp only [Submodule.coe_add,Submodule.coe_sub,Pi.add_apply,Pi.sub_apply,even_value]
  have aux {a b c d u v : ℂ} (h : (a+1*b)/2=u) (i : (c+ -1*d)/2=v) :
      (a+b)/2 + (c-(c+d)/2) = u+v := by rw [← h,← i]; ring
  exact aux (h₁ X φ) (h₂ X φ)

end NoiseMap
end
end ConformalPhi4.Volume
