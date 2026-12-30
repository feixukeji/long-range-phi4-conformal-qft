import ConformalPhi4.WardPairFactor
import ConformalPhi4.WardSourceEstimate

/-! The actual mixed corner with a source agrees with a difference of
single-mark weighted responses on two ordinary backgrounds. -/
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
variable {l : Family A} {B' : Finset Blk} (hl : Input A (2*P.κ) B' l)
  {x : Blk} (hx : x ∈ B') {j : E3 → ℝ} (hj : Ward1.BC j)
open FluctuationLaw Source

namespace SourcePlan

include R H hK hk hy hl hj in
theorem Ready.moving_corner (z : ℂ) :
    corner A g m n j (values k) (values l) 1 z - corner A g m n j (values k) (values l) 0 z =
      raw P.odd ε A.J.D.cov A.J.M.P (A.input g m n) (perturb K l z) k
        (factor A.J.M.P (smearSource j) 1) := by
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.orbit A
  obtain ⟨hs,hf,_⟩ := bulk_finite H R.small hK
  have hs' := perturb_supported hs hl.2.1.1 z
  have hf' := perturb_global hf hl.2.2.1 z
  have hκ : 0 ≤ 2*P.κ := by linarith [P.κp]
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hc := H.couplings R.small n
  obtain ⟨T⟩ := Q.stepLine (u := A.input g m n) hκ A.alpha_nonneg P.odd hd A.S.pos A.radius_pos
    hc hs' hk.2.1.1 hf' hk.2.2.1 (hk.off hy)
  let r := err A.J.M.P (smearSource j) 1
  have hr := (source_noise A.J.M hj le_rfl).1
  have ha := raw_factor (L := P.L) (e := ε) Q hκ A.alpha_nonneg A.radius_pos T hc Q' A.S.pos
    hs' hk.2.1.1 (hk.off hy) hf' hk.2.2.1 hj
  funext Z φ
  by_cases hz : IsPoly P.L 1 Z
  swap
  · erw [raw_eq T]
    simp only [Pi.sub_apply,corner,if_neg hz,sub_self]
    exact (send_support Z hz φ).symm
  refine Eq.trans ?_ (congrFun (congrFun ha Z) φ).symm
  have ht := noisy_finite (L := P.L) (e := ε) Q hκ A.alpha_nonneg A.radius_pos T hc Q' hr A.S.pos
    hz hs' hk.2.1.1 (hk.off hy) hf' hk.2.2.1 φ
  have h₀ := T.finite_output hs' hk.2.1.1 0 hz φ
  have he (X) (ψ) (ζ) : A.bulkInput g m n X ψ + weight A j ζ * values k X ψ + z*values l X ψ =
      perturb (perturb K l z) k (1+(r ζ:ℂ)) X ψ := by
    rw [show (1+(r ζ:ℂ)) = weight A j ζ by simp [r,err,weight],← hK,add_right_comm]
    rfl
  have he' (X) (ψ) : A.bulkInput g m n X ψ + z*values l X ψ =
      perturb (perturb K l z) k 0 X ψ := by
    rw [← hK]
    simp [perturb,Activity.add,Activity.smul,values]
  simp only [Pi.sub_apply]
  refine congrArg₂ (· - ·) (Eq.trans ?_ ht.symm) (Eq.trans ?_ h₀.symm)
  · simp only [corner,if_pos hz,one_mul,he]; rfl
  · simp only [corner,if_pos hz,zero_mul,add_zero,he']; rfl

include R H hK hk hy hl hj in
theorem Ready.crossing_eq :
    merge A g m n j (values k) (values l) =
      crossing P.odd ε A.J.D.cov A.J.M.P (A.input g m n) K k l
        (factor A.J.M.P (smearSource j) 1) := by
  rw [crossing,← R.moving_corner H hK hk hy hl hj,← R.moving_corner H hK hk hy hl hj]
  unfold merge
  abel

end SourcePlan
end
end ConformalPhi4.Volume
