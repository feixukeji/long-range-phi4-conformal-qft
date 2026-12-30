import ConformalPhi4.WardProbeMixed

/-! The full, untruncated spatial probe as a linear form on the
mixed norm space of real marks. -/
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
open MobileSource Dichotomy
variable {F} (G : Context F U) (floor : MobileFloor A g m)
open Abstract (Sample Column)
variable (lin : LinearRead A g m) (law : ProbeLaw A g m) (p : Column)
    (b : TestBox f)

def costProbe (D : DCutoff) (U : PairPlan P) (C : ℝ) {f : Test} (b : TestBox f) :=
  testWeight P D b.M * responsePrice D U C b.R b.M (mass (f ∘ euclid)) b.r *
    ∫ x : R3, Abstract.reach P.L ‖x‖ 0

lemma costProbe_nn (D : DCutoff) (U : PairPlan P) (hC : 0 < C) (b : TestBox f) :
    0 ≤ costProbe D U C b := by
  have hw : 0 ≤ testWeight P D b.M := zero_le_one.trans (le_max_left _ _)
  have hc := responsePrice_pos D U hC b.R b.bounded.2.1 (mass (f ∘ euclid)) b.r
  exact mul_nonneg (mul_nonneg hw hc.le) (integral_nonneg fun _ => by unfold Abstract.reach; positivity)

def scalarProbe (A : D.Dynamics P ε) (g m : ℝ) (lin : LinearRead A g m)
    (p : Column) {f : Test} (b : TestBox f) (n : ℕ) (v : A.RealV) (x : R3) :=
  p.weight (probeMean A f n x) * atSourcePoint A g m lin n 1 f b x v

include G floor in
theorem Context.scalar_bound (n : ℕ) (v : A.RealV) (x : R3) :
    ‖scalarProbe A g m lin p b n v x‖ ≤
      testWeight P D b.M * responsePrice D U C b.R b.M (mass (f ∘ euclid)) b.r *
        A.combined v.val * Abstract.reach P.L ‖x‖ 0 := by
  have ht := G.mixed_one floor b.bounded b.radius (le_rfl : mass (f ∘ euclid) ≤ mass (f ∘ euclid)) n v x
  have hw : 0 ≤ testWeight P D b.M := zero_le_one.trans (le_max_left _ _)
  unfold scalarProbe
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul (probe_weight b.bounded p n x) ht (abs_nonneg _) hw).trans_eq (by ring)

include G floor law in
theorem Context.scalar_integrable (n : ℕ) (v : A.RealV) :
    Integrable (scalarProbe A g m lin p b n v) := by
  have hm : Measurable (scalarProbe A g m lin p b n v) :=
    (weight_cont p n).measurable.mul (law.measurable b.bounded b.radius n v)
  exact ((reach_integrable P).const_mul _).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (G.scalar_bound floor lin p b n v))

def Context.integratedProbe (G : Context F U) (floor : MobileFloor A g m)
    (lin : LinearRead A g m) (law : ProbeLaw A g m) (p : Column) {f : Test}
    (b : TestBox f) (n : ℕ) : A.RealV →ₗ[ℝ] ℝ where
  toFun v := ∫ x, scalarProbe A g m lin p b n v x
  map_add' v w := by
    rw [← integral_add (G.scalar_integrable floor lin law p b n v)
      (G.scalar_integrable floor lin law p b n w)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [scalarProbe,mul_add])
  map_smul' c v := by
    rw [RingHom.id_apply,← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp [scalarProbe,mul_left_comm])

include G floor law in
theorem Context.integrated_bound (n : ℕ) (v : A.RealV) :
    |G.integratedProbe floor lin law p b n v| ≤ costProbe D U C b * A.combined v.val := by
  change |∫ x, scalarProbe A g m lin p b n v x| ≤ _
  rw [← Real.norm_eq_abs,costProbe,mul_right_comm,← integral_const_mul]
  exact norm_integral_le_of_norm_le ((reach_integrable P).const_mul _)
    (Eventually.of_forall (G.scalar_bound floor lin p b n v))

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
