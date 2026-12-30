import ConformalPhi4.WardPointComparison

/-! The two physical responses on the autonomous trajectory. The
same budget works for the local and integrated parts. -/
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
variable {F} (G : Context F U) {a : ℝ} (hy : y.lev = 0)
  {u : RealAt A y} (hp : Parity A (PairPlan.sign odd) u.val.val) (hs : Spare u.val a)

include G in
theorem Context.defect_runs (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) :
    Abstract.Runs P.L (scalingDimension ε) false (fun i => rawRate C ^ i)
      (defectResponse A g m r f) := by
  let T := mass (f ∘ euclid)
  let K := contactBudget D U C 1 R M T r
  let d := 2+shellMass D
  let H := max (evenPrice₀ P ε g m) (twoPrice A g m)
  have hT : 0 ≤ T := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨S,hd⟩ := G.setup zero_le_one hf hr hT le_rfl (le_rfl : contactBudget D U C 1 R M T r ≤ K)
  have hD : 0 ≤ d := add_nonneg zero_le_two (shellMass_nn D)
  have hH : 0 ≤ H := (evenPrice₀_nn A g m).trans (le_max_left _ _)
  have ho (i : ℕ) : 0 ≤ rawRate C ^ i := pow_nonneg (rawRate_pos _).le _
  refine ⟨K,d*H,S.budget,mul_nonneg hD hH,fun n l x => ?_⟩
  rcases paired_choice D ((P.L:ℝ)^n • x.ofLp)
    (fun t => pairPoint A g m r f t n l x) (evenPoint A g m r f n l x) with h|⟨t,ht,h⟩
  · obtain ⟨u,hu,hp,hs⟩ := F.even_input rfl (bare_cube P.L n x)
    have hv := ContactSetup.bare_witness G hp hs S l (x := x) rfl (hd n l)
    rw [hu] at hv
    exact hv.dominated S.budget ho (evenPrice₀_nn A g m) hD h
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hD)
  · obtain ⟨u,hu,hp,hs⟩ := F.pair_bare_input n x t ht
    have hv := ContactSetup.bare_witness G hp hs S l (x := x) rfl (hd n l)
    rw [hu] at hv
    exact hv.dominated S.budget ho (twoPrice_nn A g m) hD h
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hD)

include G in
theorem Context.point_runs (f : Test) (hf : HasCompactSupport f) :
    ∃ r : ℕ, Encloses (blocks r) f ∧
      Abstract.Runs P.L (scalingDimension ε) true (fun i => rawRate C ^ i)
        (derivativePoint A g m r f) ∧
      Abstract.Runs P.L (scalingDimension ε) false (fun i => rawRate C ^ i)
        (defectResponse A g m r f) := by
  obtain ⟨R,M,h⟩ := boundedTest_of_compact hf
  obtain ⟨r,hr⟩ := exists_nat_gt (R+2)
  exact ⟨r,encloses_blocks hr.le h.1,G.derivative_runs h hr.le,G.defect_runs h hr.le⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
