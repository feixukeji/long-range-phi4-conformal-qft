import ConformalPhi4.WardPointFamily

/-! Source perturbation on a real insertion with an arbitrary moving
anchor. Weight one is kept for both parity bounds. -/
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
open BMS.Joint Source FluctuationLaw
variable {S : SourcePlan P} (hs : S.Ready D ε)
  {j : E3 → ℝ} {t : ℝ} (hj : Ward1.BC j) (ht : mass j ≤ t)
  (hy : y.lev = 0) {X : Finset Blk} (hX : IsPoly P.L 0 X)
  {v : A.V y} (hv : AtMark A 0 X v.val)
open Anchored

structure MobileChange (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (y : Blk)
    (j : E3 → ℝ) (b : ℝ) where
  map : A.V y →ₗ[ℝ] A.V (parentMark P.L y)
  formula : ∀ v, (map v).val = toFineLayer P.L
    (oneMark A g m k j v.val - oneMark A g m k 0 v.val)
  real : ∀ v : A.V y, RealData v.val → RealData (map v).val
  bound : ∀ v, Spare (map v) (b * mass j * Anchored.size v)
  diagonal : ∀ v, Spare (A := A) (Anchored.even (map (Anchored.even v)) +
    (map (v-Anchored.even v) - Anchored.even (map (v-Anchored.even v))))
      (b * mass j^2 * Anchored.size v)

include F hs hj ht hy in
theorem mobile_change (k : ℕ) : Nonempty (MobileChange A g m k y j (sourceBound S t)) := by
  let q := sourcePrice N.K₁ t
  have hn : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨h₁,h₂⟩ := source_noise A.J.M hj ht
  obtain ⟨E⟩ := hs.operator F.critical hy h₁ k
  obtain ⟨U⟩ := hs.operator F.critical hy h₂ k
  have hE : S.bothPrice * (Real.sqrt q * mass j) ≤ sourceBound S t * mass j := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (le_max_left _ q) S.both_pos.le).trans (le_max_left (S.scale t) _)) hn
  have hU : S.bothPrice * (q * mass j^2) ≤ sourceBound S t * mass j^2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (le_max_right (Real.sqrt q) _) S.both_pos.le).trans (le_max_left (S.scale t) _)) (sq_nonneg _)
  refine ⟨⟨E.map,E.difference hs F.critical hy h₁,E.real hs F.critical hy h₁,
    fun v => ?_,fun v => ?_⟩⟩
  · exact (spare_noise hs F.critical hy h₁ E v).mono
      (mul_le_mul_of_nonneg_right hE (apply_nonneg _ _))
  rw [NoiseMap.diagonal hs F.critical hy h₁ E U]
  exact (spare_noise hs F.critical hy h₂ U v).mono
      (mul_le_mul_of_nonneg_right hU (apply_nonneg _ _))

namespace MobileChange
variable {b₀ : ℝ} (Q : MobileChange A g m k y j b₀)

include hs F hj ht hX hv in
theorem supported :
    AtMark A 0 (nextRegion P.L X) (Q.map v).val := by
  have he : values (A.representative v) = v.val := rep_eq _
  have h : Volume.Input A P.κ X (A.representative v) := by
    rw [Volume.Input,he]; exact ⟨hX,hv,(Anchored.spec v).field,(Anchored.spec v).star⟩
  have h₁ := hs.at_mark F.critical (h.double (Or.inl rfl)) (source_noise A.J.M hj ht).1 k
  have h₂ := hs.at_mark F.critical (h.double (Or.inl rfl))
    (source_noise A.J.M (located_zero X).1 (le_rfl : mass 0 ≤ mass 0)).1 k
  rw [he] at h₁ h₂
  have h₃ := Anchored.spec (Q.map v)
  refine ⟨h₃.support,fun Y hn φ => ?_,h₃.regular⟩
  rw [Q.formula,map_sub,Pi.sub_apply,Pi.sub_apply,rename_apply,rename_apply,
    (relabel_support h₁).2.1 Y hn φ,(relabel_support h₂).2.1 Y hn φ,sub_zero]

lemma even_bound (v : A.V y) (he : Anchored.even v = v) :
    Spare (A := A) (Anchored.even (Q.map v)) (b₀ * mass j^2 * Anchored.size v) := by
  have h := Q.diagonal v
  rw [he,sub_self,map_zero,map_zero,sub_zero,add_zero] at h
  exact h

end MobileChange
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
