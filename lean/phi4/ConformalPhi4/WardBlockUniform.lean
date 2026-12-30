import ConformalPhi4.WardBlockDiscOutput

/-! A period-independent bound for the outgoing derivative including winding polymers. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) velBoundEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (k : ℕ)

include room in
omit [NeZero P.L] in
lemma lineCost_small : lineCost P (D.center P.L ε) ≤ threshold P/3 := by
  let d := D.center P.L ε
  have hd := A.S.pos
  have he := A.S.small.range.1
  have hp := P.Ap
  have hq := P.Cp
  have hr : d^(3/4-ηB) ≤ d^(1/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd (A.S.range.2.trans room.small) (by norm_num [ηB])
  have hu : d ≤ (1+P.A)*ε := A.S.range.2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) he.le)
  have ht : d^(1/2:ℝ) ≤ (1+P.A)^2 * ε^(1/2:ℝ) := by
    refine (Real.rpow_le_rpow hd.le hu (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    rw [Real.mul_rpow (by positivity) he.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine le_trans ?_ room.bulk
  rw [bulkConstant,mul_assoc]
  have hc : P.CL+P.A ≤ coeff P := le_add_of_nonneg_right (by positivity)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hp.le)).trans
    (by rw [← add_mul]; exact mul_le_mul hc ht (by positivity) (by unfold coeff; positivity))

include hc hx hz ha room in
lemma disk_small :
    NormBound A P.κ (diskPatch A g m k x z a) (threshold P) := by
  have h₁ := disk_chart hc room.small hx hz ha k
  have h₂ := state_chart_bound (A := A) (hc.adm k) ha room.small (hc.finite k)
  have h₃ := h₁.minus h₂
  have hh : chartField a (a/3) A (diskData A g m k x z - A.bulkInput g m k) =
      chartField a (a/3) A (diskData A g m k x z) -
        chartField a (a/3) A (stateK A (A.path g m k)) := by
    funext Y ζ
    simp only [chartField,Pi.sub_apply]
    split
    · rfl
    simp
  obtain ⟨hjet,_⟩ := torusK_uniform room.toRoom hc k ha
  have hr := (torusK_bounds room.toRoom hc k ha).1
  have hb := seed_norm (A := A) (torusK_local A g m k) (torusK_supported A g m k)
    hr (fun X => (hjet X).1)
  rw [diskPatch,hh]
  obtain ⟨hl,hs,c,ht,hu,hj⟩ := hb.plus h₃
  exact ⟨hl,hs,c,ht,hu.replace (by positivity) hu.nonneg (fun _ => le_rfl)
    (by linarith [room.bulk,lineCost_small room]),hj⟩

include hc hx hz ha room in
lemma disk_weight :
    ∃ w : Pol a ℝ, RootBound ((P.L:ℝ)^5) w (1/27) ∧
      ∀ Y, JetBd A.S.rg.h P.κ Y (diskOutput a A g m k x z Y) (w Y) := by
  obtain ⟨_,_,c,hs,hr,hj⟩ := disk_small hc hx hz
    (ha.trans (Nat.le_mul_of_pos_right a P.odd.pos)) room k
  exact ⟨_,marked_numerical room ha hs hr,complex_output hc hx hz ha room hj hr.nonneg⟩

include hc hx ha room in
theorem localVelocity_bound :
    NormBound A P.κ (localVelocity A g m k x a) (2*(1/27)) := by
  have hz (θ : ℝ) : ‖circleMap 0 1 θ‖ ≤ 2 := by simp [norm_circleMap_zero]
  choose w hr hj using fun θ => disk_weight hc hx (hz θ) ha room k
  exact DiscJet.rooted (G := diskOutput a A g m k x) (by norm_num) hr
    (fun Y _ hφ z hw => (diskOutput_holomorphic hc hx ha hφ room k Y hw).differentiableWithinAt)
    hj (fun Y _ hφ => diskOutput_derivative hc hx ha hφ room k Y)
    (localVelocity_local hc hx ha room k) (localVelocity_supported hc hx ha k)

include hc hx room in
theorem localVelocity_lift :
    DerivativeLift A g m (k+1) (hc.tangent k x) (localVelocity A g m k x) := by
  refine ⟨fun Y hy => ?_,2*(1/27),?_⟩
  · filter_upwards [updated_agrees hc k x Y hy,eventually_ge_atTop 29] with a h ha _ ψ hψ
    exact (localVelocity_eq hc hx ha hψ room k _).trans (h ψ hψ)
  filter_upwards [eventually_ge_atTop 29] with a ha _ using localVelocity_bound hc hx ha room k

end
end ConformalPhi4.Volume
