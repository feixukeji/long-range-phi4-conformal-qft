import ConformalPhi4.WardInitialSeed
import ConformalPhi4.WardPairCorner
import ConformalPhi4.WardPairPlan

/-! A bounded sequence of initial steps, including the first step
from the larger regulator. We keep the spare output weight. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Volume EndPoint Classical
set_option maxHeartbeats 1300000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m R M : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk} {r n : ℕ} {f : Test}
  {j : E3 → ℝ} {L : ℕ} {k : Family A}
open BMS.Reality FSp
variable (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hu : UnitsSmall P ε)
  (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
variable {U : PairPlan P} (hU : U.Ready D ε) {T : ℝ}
  (hj : Located B j) (ht : mass j ≤ T)
open BMS.Joint
attribute [local irreducible] Dg

def stepPrice (U : PairPlan P) (T : ℝ) :=
  Joint.Pair.responsePrice P.L P.K₀ U.CL U.es U.er * factorCost N.K₁ T

lemma step_pos (U : PairPlan P) (T : ℝ) : 0 < stepPrice U T :=
  mul_pos (Joint.Pair.responsePrice_pos P.odd P.kp U.cp U.sp U.rp) (factorCost_pos _ _)

include hc hU hj ht in
theorem weighted_step (n : ℕ) (hk : Volume.Input A (2*P.κ) B k) :
    let w := oneMark A g m n j (values k)
    let a := ENNReal.ofReal (stepPrice U T)
    AtMark A 1 (cover P.L B) w ∧
    large A 1 11 P.κ w ≤ a * large A 0 0 (2*P.κ) (values k) ∧
    Volume.star A 1 11 w ≤ a * U.charge A k := by
  intro w a
  obtain ⟨x,hx⟩ := hk.1.1.1
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := hU.source.orbit A
  obtain ⟨h₀,hS⟩ := hU.extract A
  obtain ⟨K,hK,⟨V⟩⟩ := hU.source.line hc hk hx n
  obtain ⟨hs,hf,hz⟩ := bulk_finite hc hU.source.small hK
  obtain ⟨h₁,h₂⟩ := hU.gates hc hK
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  let u := A.input g m n
  let r := Source.factor A.J.M.P (FluctuationLaw.smearSource j) 1
  have he : w = Joint.raw P.odd ε A.J.D.cov A.J.M.P u K k r := by
    have h := hU.source.moving_corner hc hK hk hx hk hj.1 0
    have hq : perturb K k 0 = K := by
      apply activities_ext; funext X φ; simp [perturb,Activity.add,Activity.smul]
    rw [hq] at h
    refine Eq.trans ?_ h
    unfold w oneMark
    funext X φ; simp only [Pi.sub_apply,corner,zero_mul]
  have hr := factor_noise A.J.M hj.1 ht
  have h := Joint.Pair.raw_bound (L := P.L) (e := ε) Q (by linarith [P.κp]) A.alpha_nonneg
    A.radius_pos V (hc.couplings hU.source.small n) Q' hr A.S.pos hd A.double_scale hs hk.2.1.1
    (hk.off hx) hf hk.2.2.1 hz hk.2.2.2 U.src.large U.bp U.root h₀ hS P.κp.le
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (hc.adm n) P.kp U.cp U.sp U.rp U.budget
  refine ⟨hU.source.at_mark hc hk (source_noise A.J.M hj.1 ht).1 n,?_⟩
  have hb : ENNReal.ofReal (U.β/4) ≤ ENNReal.ofReal (U.β/2) :=
    ENNReal.ofReal_le_ofReal (by linarith [U.bp])
  rw [he]
  exact ⟨h.2.2.2.1 (h₁.trans hb),h.2.2.2.2 (h₂.trans hb)⟩

lemma relabel_support {w : Data A} (h : AtMark A 1 (cover P.L B) w) :
    AtMark A 0 (nextRegion P.L B) (relabelRemainder P.L 0 1 w) := by
  refine ⟨relabelRemainder_supported _,?_,fun X => ?_⟩
  · intro X hn φ
    unfold relabelRemainder
    split_ifs with hx
    · apply h.2.1
      intro hh
      apply hn
      have ht := image_subset_image (f := blockAtLayer 0) hh
      rwa [image_blockAtLayer_image hx.2] at ht
    · rfl
  by_cases hx : IsPoly P.L 0 X
  · exact relabelRemainder_regular P.odd.pos (fun Y _ => h.2.2 Y) X hx
  rw [show relabelRemainder P.L 0 1 w X = fun _ => 0 from funext (relabelRemainder_supported w X hx)]
  exact Regular.const _

include hc hU hj ht in
theorem first_step (n : ℕ) (hk : Volume.Input A (2*P.κ) B k) :
    let w := relabelRemainder P.L 0 1 (oneMark A g m n j (values k))
    AtMark A 0 (nextRegion P.L B) w ∧
    large A 0 0 P.κ w ≤ ENNReal.ofReal (stepPrice U T) * large A 0 0 (2*P.κ) (values k) := by
  obtain ⟨ha,hb,_⟩ := weighted_step hc hU hj ht n hk
  refine ⟨relabel_support ha,?_⟩
  unfold large
  rw [relabelRemainder_globalFieldNorm P.odd.pos _ _ _ (fun X _ => (ha.2.2 X).fixed.smooth 0)]
  exact (polymerNorm_weight_mono (by norm_num : (0:ℝ) ≤ 11) _).trans hb

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
