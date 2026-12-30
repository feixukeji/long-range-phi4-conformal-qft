import ConformalPhi4.WardCleanPlan

/-! Linearity for the translated input under the doubled regulator. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 3000000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg
variable {S : SourcePlan P} (R : S.Ready D ε) (H : A.Critical g m)
  (T : StepLine A.J.M P.odd (A.input g m n) K k y)
  (hK : values K = A.bulkInput g m n)
  (hk : Input A (2*P.κ) B k) (hy : y ∈ B)



namespace SourcePlan
variable {j : E3 → ℝ} {t : ℝ} (hj : Ward1.BC j) (ht : Volume.mass j ≤ t)
  {u v : Family A} (hu : Input A (2*P.κ) B u) (hv : Input A (2*P.κ) B v)

include R H T hK hk hy hj in
theorem Ready.full_response :
    oneMark A g m n j (values k) =
      response T (Source.factor A.J.M.P (FluctuationLaw.smearSource j) 1) := by
  have h := R.moving_corner H hK hk hy hk hj 0
  have hq : perturb K k 0 = K := by
    apply activities_ext; funext X φ; simp [perturb,Activity.add,Activity.smul]
  rw [hq] at h
  refine Eq.trans ?_ (h.trans (Joint.raw_eq T _))
  unfold oneMark
  funext X φ; simp only [Pi.sub_apply,corner,zero_mul]

include R H hk hj ht hu hv in
theorem Ready.subtract (he : values k = values u - values v) (n : ℕ) :
    oneMark A g m n j (values k) =
      oneMark A g m n j (values u) - oneMark A g m n j (values v) := by
  obtain ⟨y,hy⟩ := hk.1.1.1
  obtain ⟨K,hK,⟨T⟩⟩ := R.line H hk hy n
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.orbit A
  obtain ⟨hs,hf,_⟩ := bulk_finite H R.small hK
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hκ : 0 ≤ 2*P.κ := by linarith [P.κp]
  have line (w : Family A) (hw : Input A (2*P.κ) B w) :=
    Q.stepLine (K := K) (w := w) (u := A.input g m n) hκ A.alpha_nonneg P.odd
      hd A.S.pos A.radius_pos (H.couplings R.small n) hs hw.2.1.1 hf hw.2.2.1 (hw.off hy)
  obtain ⟨T₁⟩ := line u hu
  obtain ⟨T₂⟩ := line v hv
  rw [R.full_response H T hK hk hy hj,R.full_response H T₁ hK hu hy hj,
    R.full_response H T₂ hK hv hy hj]
  have h (X) (φ) : k X φ = 1*u X φ + (-1)*v X φ := by
    change values k X φ = _
    rw [he,Pi.sub_apply,Pi.sub_apply,one_mul,neg_one_mul,← sub_eq_add_neg]; rfl
  funext X φ
  simpa only [Pi.sub_apply,one_mul,neg_one_mul,sub_eq_add_neg] using!
    response_mark (L := P.L) (e := ε) Q hκ A.alpha_nonneg A.radius_pos T (H.couplings R.small n)
      Q' (factor_noise A.J.M hj ht) A.S.pos hs hf T₁ T₂ hu.2.1.1 hv.2.1.1 (hu.off hy)
      (hv.off hy) hu.2.2.1 hv.2.2.1 h X φ

end SourcePlan
end
end ConformalPhi4.Volume
