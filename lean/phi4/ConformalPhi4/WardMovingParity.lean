import ConformalPhi4.WardMovingResidual
import ConformalPhi4.WardInitialStep

/-! The summed scalar projection preserves the whole source region.
It commutes with parity even without spatial reflection invariance. -/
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
open Volume Wick EndPoint
variable {X Y Z : Finset Blk} {K : Family A}
  (H : A.Critical g m) (hr : A.WickReady) (hu : UnitsSmall P ε)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (h₈ : X.card ≤ 8)
variable (hm : ModeReady P ε) (hy : y.lev = 0) (odd : Bool)
  {v : A.V y} (hv : RealData v.val)
open BMS.Reality (RealData)
open Initial
variable (E : Operators A g m C B k y)
  (hL : (4096:ℝ)^9 ≤ P.L)
variable (U : CoverUnits A g m k y)

lemma moving_flip (g m : ℝ) (k : ℕ) (v : A.V y) (X : Finset Blk) :
    A.movingCoeff g m k false (Anchored.flip v) X = A.movingCoeff g m k false v X := by
  change (matchZero (A.averageData (Anchored.flip v) X) (A.fineV g m k X)).re =
    (matchZero (A.averageData v X) (A.fineV g m k X)).re
  unfold matchZero averageData meanMark
  rw [A.J.M.integral_flip]
  simp only [add_zero,map_neg,congrFun (rep_eq (Anchored.flip v)) X,congrFun (rep_eq v) X,
    Anchored.flip_val,neg_neg]

lemma moving_even (g m : ℝ) (k : ℕ) (v : A.V y) (X : Finset Blk) :
    A.movingCoeff g m k false (Anchored.even v) X = A.movingCoeff g m k false v X := by
  have he : A.averageData (Anchored.even v) X 0 = A.averageData v X 0 := by
    unfold averageData meanMark
    simp only [add_zero,congrFun (rep_eq (Anchored.even v)) X,congrFun (rep_eq v) X,NoiseMap.even_value]
    let f := fun ζ => v.val X (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ)
    have hf : Integrable f A.J.M.P := by
      by_cases hx : IsPoly P.L 0 X
      · have h := integrable_average v X hx 0
        simp only [add_zero,congrFun (rep_eq v) X] at h
        exact h
      have h : f = fun _ => 0 := funext fun _ => (Anchored.spec v).support X hx _
      rw [h]; exact integrable_zero _ _ _
    have hg : Integrable (fun ζ => f (-ζ)) A.J.M.P := by
      have h := integrable_average (A := A) (Anchored.flip v) X
      by_cases hx : IsPoly P.L 0 X
      · have hj := h hx 0
        simp only [add_zero,congrFun (rep_eq (Anchored.flip v)) X,Anchored.flip_val] at hj
        simpa only [f,map_neg] using hj
      simp [f,(Anchored.spec v).support X hx]
    have h' : (∫ ζ, (f ζ + f (-ζ))/2 ∂A.J.M.P) = ∫ ζ, f ζ ∂A.J.M.P := by
      rw [integral_div,integral_add hf hg,← A.J.M.integral_flip f]
      ring
    simpa only [f,map_neg] using h'
  change (matchZero (A.averageData (Anchored.even v) X) (A.fineV g m k X)).re =
    (matchZero (A.averageData v X) (A.fineV g m k X)).re
  rw [matchZero,matchZero,he]

lemma moving_off (g m : ℝ) (k : ℕ) {v : A.V y} (hz : AtMark A 0 X v.val)
    (hY : ¬ X ⊆ Y) : A.movingCoeff g m k false v Y = 0 := by
  simp only [movingCoeff,pick,Bool.false_eq_true,if_false,matchZero,averageData,meanMark,
    congrFun (rep_eq v) Y,hz.2.1 _ hY,integral_zero,zero_mul,Complex.zero_re]

namespace CoverUnits

include H in
lemma even_rem (v : A.V y) :
    U.remainder E (Anchored.even v) = Anchored.even (U.remainder E v) := by
  have he : A.movingCoeff g m k false (Anchored.even v) =
      A.movingCoeff g m k false v := funext (moving_even _ _ _ _)
  rw [remainder,remainder,he,map_sub,(E.parity H v).1,U.subtractor_even]

include H in
lemma real_rem {v : A.V y} (hv : RealData v.val) : RealData (U.remainder E v).val :=
  (A.realSpace _).sub_mem (E.real H v hv) (U.subtractor_real _)

lemma subtractors_at {v : A.V y} (hz : AtMark A 0 X v.val) :
    AtMark A 0 (nextRegion P.L X) (U.subtractors (A.movingCoeff g m k false v)).val := by
  have h := Anchored.spec (U.subtractors (A.movingCoeff g m k false v))
  refine ⟨h.support,fun Y hn φ => ?_,h.regular⟩
  rw [subtractors,Submodule.coe_sum,Finset.sum_apply,Finset.sum_apply]
  refine sum_eq_zero fun Z hZ => ?_
  by_cases hx : X ⊆ Z
  · have hw : nextRegion P.L X ⊆ nextRegion P.L Z := image_mono _ (image_mono _ hx)
    have hu : unitMark A g m (k+1) (nextRegion P.L Z) Y φ = 0 := by
      by_contra hne
      exact hn (hw.trans (Fill.unit_contains hne))
    rw [Submodule.coe_smul_of_tower,U.exact_unit Z hZ,Pi.smul_apply,Pi.smul_apply,hu,smul_zero]
  rw [moving_off _ _ _ hz hx,zero_smul]
  rfl

include H in
lemma remainder_at {v : A.V y} (hz : AtMark A 0 X v.val) (hx : IsPoly P.L 0 X)
    {S : SourcePlan P} (R : S.Ready D ε) :
    AtMark A 0 (nextRegion P.L X) (U.remainder E v).val := by
  have he : values (A.representative v) = v.val := rep_eq _
  have h : Volume.Input A P.κ X (A.representative v) := by
    rw [Volume.Input,he]; exact ⟨hx,hz,(Anchored.spec v).field,(Anchored.spec v).star⟩
  have hj := Joint.source_noise A.J.M (located_zero X).1 (le_rfl : mass 0 ≤ mass 0)
  have ht := R.at_mark H (h.double (Or.inl rfl)) hj.1 k
  rw [he] at ht
  have hf := relabel_support ht
  have hr := Anchored.spec (U.remainder E v)
  refine ⟨hr.support,fun Y hy φ => ?_,hr.regular⟩
  rw [remainder,Submodule.coe_sub,Pi.sub_apply,Pi.sub_apply,E.free_formula H,rename_apply,
    hf.2.1 Y hy φ,(U.subtractors_at hz).2.1 Y hy φ,sub_zero]

end CoverUnits
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
