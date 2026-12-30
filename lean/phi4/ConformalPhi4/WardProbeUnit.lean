import ConformalPhi4.WardProbeReduction
import ConformalPhi4.WardReducedJoin

/-! Mixed budgets for deleting the background from the initial unit. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)
variable {u v z : Data A} (hX : IsPoly P.L 0 X)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
open BMS.Unit

def attachRate (P : Plan N) :=
  max ((P.CL + P.A) * P.A^(1/2:ℝ)) ((P.CL + P.A) * P.A^2)

lemma attachRate_pos (P : Plan N) : 0 < attachRate P := by
  have := P.Cp
  have := P.Ap
  unfold attachRate
  positivity

lemma attachRate_le (A : D.Dynamics P ε) :
    unitField P ε ≤ attachRate P * ε^(1/2:ℝ) ∧ unitStar P ε ≤ attachRate P * ε^(1/2:ℝ) := by
  have := P.Cp
  have := P.Ap
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  refine ⟨mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity),?_⟩
  have hp : ε^2 ≤ ε^(1/2:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num)
  exact mul_le_mul (le_max_right _ _) hp (by positivity) (attachRate_pos P).le

structure Stripped (A : D.Dynamics P ε) (X : Finset Blk) (u v : Data A) (a : ℝ) : Prop where
  full : Budget A X u a
  error : Budget A X (u-v) (attachRate P * a * ε^(1/2:ℝ))
  off : ∀ Y, Y ≠ X → v Y = fun _ => 0

lemma Stripped.mono (h : Stripped A X u v a) (hd : a ≤ d) : Stripped A X u v d := by
  have := attachRate_pos P
  have := A.S.small.range.1
  exact ⟨h.full.mono hd,h.error.mono (by gcongr),h.off⟩

def baseUnit (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (X : Finset Blk) :=
  pureWeight (A.physicalWeight g m n) X

include F hX in
theorem strip_unit (n : ℕ) :
    Stripped A X (unitMark A g m n X) (baseUnit A g m n X) (fillPrice P X) := by
  obtain ⟨hs,_,hb,_⟩ := Initial.unit_bound F.critical F.small.1.1 F.units n hX
  have hp := fill_pos P X
  refine ⟨⟨hX,hs,hp.le,(PairPlan.mixed_le F.small _).trans hb⟩,?_,
    fun Y hY => funext fun _ => if_neg hY⟩
  have H := F.critical
  obtain ⟨k,hk⟩ := H.represents n
  have hv := H.physical_good F.small.1.1 n hX
  have hk' : SupportedOnPolymers P.L 0 (fun X => k X) := by
    rw [hk]; exact stepInputK_supported _ (H.adm n).support
  have hu := (H.unit_rates F.small.1.1 n).1
  rw [← hk] at hu
  have hε := A.S.small.range.1
  have := P.Ap
  have := P.Cp
  have hc := attachRate_pos P
  rw [unit_eq (K := k) hk,baseUnit,BMS.Unit.mark,add_sub_cancel_left]
  refine ⟨hX,⟨correction_support hX hk',fun Y hy => correction_off hy,hv.correction_regular⟩,
    by positivity,?_⟩
  refine (PairPlan.mixed_le F.small _).trans ((Fill.correction_any hv P.odd hk' hX A.radius_pos.le
    (.inl rfl) (q := some P.κ) (by simpa using P.κp.le) (by unfold unitField; positivity)
    (by linarith [F.units.1]) hu).trans ?_)
  rw [← ENNReal.ofReal_mul (by unfold unitField; positivity),mul_right_comm (attachRate P)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (attachRate_le A).1 hp.le)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
