import ConformalPhi4.WardSourceParameters

/-! Source bounds on one autonomous critical orbit. -/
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

namespace SourcePlan

def rawPrice (S : SourcePlan P) := responsePrice P.L P.K₀ S.CL S.es S.er

lemma rawPrice_pos (S : SourcePlan P) : 0 < S.rawPrice :=
  responsePrice_pos P.odd P.kp S.hp S.sp S.rp

include R H hk hy in
theorem Ready.line (n : ℕ) :
    ∃ K : Family A, values K = A.bulkInput g m n ∧
      Nonempty (StepLine A.J.M P.odd (A.input g m n) K k y) := by
  obtain ⟨K,hK⟩ := H.represents n
  obtain ⟨G,hG⟩ := (R.orbit A).1
  obtain ⟨hs,hf,_⟩ := bulk_finite H R.small (K := K) hK
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  exact ⟨K,hK,hG.stepLine (K := K) (w := k) (u := A.input g m n) (by linarith [P.κp]) A.alpha_nonneg P.odd hd A.S.pos A.radius_pos
    (H.couplings R.small n) hs hk.2.1.1 hf hk.2.2.1 (hk.off hy)⟩

include R H T hK hk hy in
theorem Ready.weighted {r : Sm → ℝ} {b : ℝ} (hr : Noise A.J.M.P r b) :
    let a := ENNReal.ofReal (S.rawPrice * b)
    let F := response T r
    SupportedOnPolymers P.L 1 F ∧ Joint.At (up (L := P.L) y) F ∧ (∀ X, Regular (F X)) ∧
    Volume.large A 1 10 P.κ F ≤ a * Volume.large A 0 0 (2*P.κ) (values k) ∧
    star A 1 10 F ≤ a * (ENNReal.ofReal S.K₂ *
      mixedInput k P.L A.S.rg.h A.S.rg.t (2*P.κ)) := by
  obtain ⟨⟨_,hQ⟩,⟨_,_,_,hQ'⟩,h₀,hS⟩ := R.orbit A
  obtain ⟨hs,hf,ht⟩ := bulk_finite H R.small hK
  obtain ⟨h₁,h₂⟩ := R.gates H hK
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  exact response_bound (L := P.L) (e := ε) hQ (by linarith [P.κp]) A.alpha_nonneg A.radius_pos
    T (H.couplings R.small n) hQ' hr A.S.pos hd A.double_scale hs hk.2.1.1 (hk.off hy)
    hf hk.2.2.1 ht hk.2.2.2 S.large S.bp S.root h₀ hS P.κp.le (by norm_num : (0:ℝ) ≤ 1/64)
    (by norm_num) (H.adm n) P.kp S.hp S.sp S.rp S.budget h₁ h₂

def bothPrice (S : SourcePlan P) := max S.rawPrice (S.rawPrice * S.K₂ * (1 + P.starCost))

lemma both_pos (S : SourcePlan P) : 0 < S.bothPrice := S.rawPrice_pos.trans_le (le_max_left _ _)

include R H T hK hk hy in
theorem Ready.costs {r : Sm → ℝ} {b : ℝ} (hr : Noise A.J.M.P r b) :
    Costs A (2*P.κ) (S.bothPrice * b) (values k) (response T r) := by
  obtain ⟨_,_,_,hf,ht⟩ := R.weighted H T hK hk hy hr
  have h₀ : 0 ≤ P.starCost := by
    have := P.cp
    have := N.hi_pos
    unfold Plan.starCost; positivity
  have hp := S.rawPrice_pos
  have hn := hr.nn
  have h₂ := S.kp
  let a := Volume.large A 0 0 (2*P.κ) (values k)
  let z := star A 0 0 (values k)
  let F := response T r
  have h₁ : Volume.large A 1 0 P.κ F ≤ ENNReal.ofReal (S.rawPrice*b) * a :=
    (polymerNorm_weight_mono (L := P.L) (i := 1) (by norm_num : (0:ℝ) ≤ 10)
      (fun X => fieldNorm A.S.rg.h P.κ (F X))).trans hf
  have h₃ : star A 1 0 F ≤ ENNReal.ofReal (S.rawPrice*b*S.K₂) *
      (z + ENNReal.ofReal (P.starCost*ε^(9/4:ℝ)) * a) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hp.le hn),mul_assoc]
    refine (polymerNorm_weight_mono (L := P.L) (i := 1) (by norm_num : (0:ℝ) ≤ 10)
      (fun X => zeroFieldNorm A.S.rg.t (F X))).trans (ht.trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal A.S.ratio) zero_le)) zero_le) zero_le
  have h := mix_bound A.S.small.range.1 (A.S.small.range.2.trans (by norm_num)) h₀
    (by positivity) h₁ h₃
  have he : max (S.rawPrice*b) (S.rawPrice*b*S.K₂*(1+P.starCost)) = S.bothPrice * b := by
    rw [bothPrice,max_mul_of_nonneg _ _ hn]; congr 1; ring
  rw [he] at h
  exact h

end SourcePlan
end
end ConformalPhi4.Volume
