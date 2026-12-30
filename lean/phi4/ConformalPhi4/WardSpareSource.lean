import ConformalPhi4.WardSpare
import ConformalPhi4.WardTransportChange

/-! The source difference and its diagonal parity part retain one
power of the polymer weight when the second unit is collected. -/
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
open Volume
variable {a b : ℝ} {v w : A.V y}
open BMS.Joint Source FluctuationLaw
variable {r : Sm → ℝ} {S : SourcePlan P} (R : S.Ready D ε) (H : A.Critical g m)

include R H in
theorem spare_noise (hy : y.lev = 0) (hr : BMS.Joint.Noise A.J.M.P r b)
    (E : NoiseMap A g m k y r) (v : A.V y) :
    Spare (E.map v) (S.bothPrice * b * Anchored.size v) := by
  have hp := S.both_pos
  have hn := hr.nn
  obtain ⟨_,_,hreg,hf,_⟩ := R.weighted H (E.line v) E.background (source_input hy v)
    (mem_singleton_self _) hr
  have he : values (A.representative v) = v.val := rep_eq v
  rw [he] at hf
  refine ⟨mul_nonneg (by positivity) (apply_nonneg _ _),?_⟩
  rw [E.formula,rename_apply,ENNReal.ofReal_mul (by positivity),Anchored.size_eq]
  unfold Volume.large
  rw [relabelRemainder_globalFieldNorm P.odd.pos _ _ _ (fun X _ => (hreg X).fixed.smooth 0)]
  exact (polymerNorm_weight_mono (by norm_num : (1:ℝ) ≤ 10) _).trans
    (hf.trans (mul_le_mul (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hn))
      (large_double (Or.inl rfl)) zero_le zero_le))

namespace Frame
variable {F : Frame A g m C B} {j : E3 → ℝ} {t : ℝ} (hj : Ward1.BC j) (ht : mass j ≤ t)
    (Q : Change F k j (sourceBound S t))

include R hj ht in
theorem Change.spare (v : A.RealV) :
    Spare (Q.map v).val (sourceBound S t * mass j * Anchored.size v.val) ∧
    Spare (diagonalR A Q.map v).val (sourceBound S t * mass j^2 * Anchored.size v.val) := by
  let q := sourcePrice N.K₁ t
  have hn : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨h₁,h₂⟩ := source_noise A.J.M hj ht
  obtain ⟨E⟩ := R.operator F.critical (y := Δ₀) rfl h₁ k
  obtain ⟨U⟩ := R.operator F.critical (y := Δ₀) rfl h₂ k
  let M := A.move (parent_origin P)
  have he (w : A.RealV) : (Q.map w).val = M (E.map w.val) := by
    apply Subtype.ext
    have hh := Q.formula w
    change (F.freeR k w).val.val + (Q.map w).val.val = _ at hh
    rw [F.free_formula] at hh
    unfold M
    rw [move_val,E.difference R F.critical rfl h₁,map_sub,← hh,add_sub_cancel_left]
  have hu : (diagonalR A Q.map v).val = M (U.map v.val) := by
    have h := NoiseMap.diagonal R F.critical (y := Δ₀) rfl h₁ E U v.val
    simp only [diagonalR,Submodule.coe_add,Submodule.coe_sub,realEven_apply,he,← h,
      map_add,map_sub,M,even_move]
  have hE : S.bothPrice * (Real.sqrt q * mass j) ≤ sourceBound S t * mass j := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (le_max_left _ q) S.both_pos.le).trans (le_max_left (S.scale t) _)) hn
  have hU : S.bothPrice * (q * mass j^2) ≤ sourceBound S t * mass j^2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (le_max_right (Real.sqrt q) _) S.both_pos.le).trans (le_max_left (S.scale t) _)) (sq_nonneg _)
  rw [he,hu]
  exact ⟨((spare_noise R F.critical rfl h₁ E v.val).move _).mono
    (mul_le_mul_of_nonneg_right hE (apply_nonneg _ _)),
    ((spare_noise R F.critical rfl h₂ U v.val).move _).mono
    (mul_le_mul_of_nonneg_right hU (apply_nonneg _ _))⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
