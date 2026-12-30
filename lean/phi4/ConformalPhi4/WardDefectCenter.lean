import ConformalPhi4.WardAverageMirror
import ConformalPhi4.WardBareEven
import ConformalPhi4.WardMobileSpare

/-! The full local defect, with the pair integral included before
the first scalar subtraction. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
open Wick
variable {X : Finset Blk}
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

def defectMark (A : D.Dynamics P ε) (g m : ℝ) :=
  evenData A g m Δ₀ 0 + (1/2:ℝ) • averageSum A g m

def defectPrice (A : D.Dynamics P ε) (g m : ℝ) :=
  evenPrice₀ P ε g m + (∑ _y ∈ blocks 1, |(-1/2:ℝ)|) * averagePrice A g m

lemma defect_symmetric (A : D.Dynamics P ε) (g m : ℝ) (i : Fin 3) :
    Mirror.Symmetric i (defectMark A g m) := by
  have h (j : Power) : Mirror.Symmetric i (wickData A g m 0 Δ₀ 0 j) := Wick.symmetric j i
  intro X φ ψ hr
  simp only [defectMark,evenData,Pi.add_apply,Pi.smul_apply,h _ X φ ψ hr,
    average_symmetric A g m i X φ ψ hr]

include F in
theorem defect_input :
    ∃ v : A.RealV, v.val.val = defectMark A g m ∧
      v.val ∈ A.physical Δ₀ 1 ∧ Spare v.val (defectPrice A g m) := by
  obtain ⟨u,hu,hp,hs⟩ := F.even_input rfl origin_cube
  choose! z hz he hb using fun y (hy : y ∈ blocks 1) => F.average_input hy
  let v : A.RealV := u - ∑ y ∈ blocks 1, (-1/2:ℝ) • z y
  have hv : v.val.val = defectMark A g m := by
    have h : (∑ y ∈ blocks 1, (z y).val.val) = averageSum A g m :=
      sum_congr rfl hz
    simp only [v,Submodule.coe_add,Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_smul_of_tower,hu,
      ← Finset.smul_sum,h,neg_div,neg_smul,sub_neg_eq_add,defectMark]
  have hv' : Anchored.even v.val = v.val := by
    have h₁ : Anchored.even u.val = u.val := pure_even hp
    have h₂ (y) (hy : y ∈ blocks 1) : Anchored.even (z y).val = (z y).val := pure_even (he y hy)
    simp only [v,Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      map_sub,map_sum,map_smul,h₁]
    exact congrArg (u.val - ·) (sum_congr rfl fun y hy => by rw [h₂ y hy])
  refine ⟨v,hv,⟨v.property,?_,?_⟩,?_⟩
  · rw [hv]; exact defect_symmetric A g m
  · rw [one_smul]; exact (Anchored.even_iff _).mp hv'
  · simp only [v,Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_smul_of_tower]
    exact sub_family hs (blocks 1) (fun y => (z y).val) (fun _ => -1/2) hb

theorem defect_center :
    ∃ z : ℝ × ℝ × A.Center 1, (F.readEven 0 z).val = defectMark A g m ∧
      Spare (F.readEven 0 z) (defectPrice A g m) ∧ z.1 = 0 ∧ z.2.1 = 0 := by
  obtain ⟨v,hv,hp,hs⟩ := F.defect_input
  let z : ℝ × ℝ × A.Center 1 := (0,0,⟨v.val,hp⟩)
  have he : F.readEven 0 z = v.val := by rw [readEven_apply]; simp [z]
  exact ⟨z,by rw [he,hv],by rw [he]; exact hs,rfl,rfl⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
