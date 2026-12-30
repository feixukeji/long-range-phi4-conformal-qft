import ConformalPhi4.WardMassAxes

/-! The grid sum is continuous in the mixed norm at depth one. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling Classical FSp BMS.Reality BMS.Projection EndPoint BMS.Wick Volume
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {X : Finset Blk} {U : PairPlan P}
  (F : Dynamics.Frame A g m C B)
open Initial MobileSource Dichotomy
variable {F} (G : Context F U) (floor : MobileFloor A g m) (lin : LinearRead A g m)
  {f : Initial.Test} (b : TestBox f)


def gridPrice (D : DCutoff) (U : PairPlan P) (C : ℝ) {f : Initial.Test} (b : TestBox f) :=
  responsePrice D U C b.R b.M (mass (f ∘ euclid)) b.r

lemma gridPrice_pos (D : DCutoff) (U : PairPlan P) (hC : 0 < C) (b : TestBox f) :
    0 < gridPrice D U C b :=
  responsePrice_pos D U hC b.R b.bounded.2.1 _ _

def gridCost (D : DCutoff) (U : PairPlan P) (C : ℝ) {f : Initial.Test} (b : TestBox f) :=
  gridPrice D U C b * ∑' z, Abstract.reach P.L ‖gridPoint z‖ 0

lemma gridCost_nn (D : DCutoff) (U : PairPlan P) (hC : 0 < C) (b : TestBox f) :
    0 ≤ gridCost D U C b :=
  mul_nonneg (gridPrice_pos D U hC b).le (tsum_nonneg fun _ => by unfold Abstract.reach; positivity)

include G floor in
lemma Context.grid_bound (n : ℕ) (v : A.RealV) (z : Fin 3 → ℤ) :
    ‖atSourcePoint A g m lin n 1 f b (gridPoint z) v‖ ≤
      gridPrice D U C b * A.combined v.val * Abstract.reach P.L ‖gridPoint z‖ 0 := by
  rw [Real.norm_eq_abs]
  exact G.mixed_one floor b.bounded b.radius le_rfl n v (gridPoint z)

include G floor in
lemma Context.grid_summable (n : ℕ) (v : A.RealV) :
    Summable fun z => atSourcePoint A g m lin n 1 f b (gridPoint z) v :=
  Summable.of_norm_bounded ((grid_reach P 0).mul_left _) (G.grid_bound floor lin b n v)

def Context.gridRead (G : Context F U) (floor : MobileFloor A g m) (lin : LinearRead A g m)
    {f : Initial.Test} (b : TestBox f) (n : ℕ) : A.RealV →ₗ[ℝ] ℝ where
  toFun v := ∑' z, atSourcePoint A g m lin n 1 f b (gridPoint z) v
  map_add' v w := by
    simp only [map_add]
    exact (G.grid_summable floor lin b n v).tsum_add (G.grid_summable floor lin b n w)
  map_smul' c v := by simp [tsum_mul_left]

lemma Context.grid_cost (n : ℕ) (v : A.RealV) :
    |G.gridRead floor lin b n v| ≤ gridCost D U C b * A.combined v.val := by
  have h := G.grid_summable floor lin b n v
  change |∑' z, atSourcePoint A g m lin n 1 f b (gridPoint z) v| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm h.norm).trans ((h.norm.tsum_le_tsum
    (G.grid_bound floor lin b n v) ((grid_reach P 0).mul_left _)).trans_eq ?_)
  rw [tsum_mul_left,gridCost,mul_right_comm]

variable (hf : HasCompactSupport f)

lemma Context.test_grid (n : ℕ) (x : A.Tangent) :
    (G.bulk floor lin).test hf 1 n x =
      G.gridRead floor lin (chooseBox f hf) n (F.markMap n x) := by
  change (∑' z, F.blockResponse lin n 1 f z x) = ∑' z,
    atSourcePoint A g m lin n 1 f (chooseBox f hf) (gridPoint z) (F.markMap n x)
  exact tsum_congr fun z => blockResponse_eq lin n 1 hf z x

theorem Context.nonmass_test (n : ℕ) (x : A.Tangent) :
    |(G.bulk floor lin).test hf 1 n (x-x.1 • e A.Stable)| ≤
      gridCost D U C (chooseBox f hf) * nonmassPrice P * A.S.rg.nonmass x := by
  rw [G.test_grid floor lin hf,mul_assoc]
  exact (G.grid_cost floor lin _ _ _).trans (mul_le_mul_of_nonneg_left (F.nonmass_bound _ _)
    (gridCost_nn D U G.cp _))

theorem Context.mass_test (n : ℕ) :
    |-(G.bulk floor lin).test hf 1 n (e A.Stable) -
      A.S.rg.b * G.gridRead floor lin (chooseBox f hf) n (F.cellVector n .square)| ≤
      gridCost D U C (chooseBox f hf) * (10*errorCap P*ε^2) := by
  have h := (G.grid_cost floor lin (chooseBox f hf) n _).trans
    (mul_le_mul_of_nonneg_left (F.mass_error n) (gridCost_nn D U G.cp _))
  rw [map_add,map_smul,smul_eq_mul] at h
  rw [G.test_grid floor lin hf,sub_eq_add_neg,← neg_add,abs_neg]
  exact h

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
