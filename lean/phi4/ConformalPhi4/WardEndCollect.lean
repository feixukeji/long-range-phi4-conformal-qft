import ConformalPhi4.WardSplitUnit

/-! Absolute convergence permits reversal of the terminal pair.
The collected-unit identity therefore holds at either anchor. -/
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
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable (hε : Small P ε) (hl : Limits A g m)
variable (hx : x.lev = 0) (hy : y.lev = 0)
variable {B₀ : Finset Blk}
open Extraction

include H hε hl hx hy in
theorem separate_comm (k : ℕ) (u : A.V x) (v : A.V y) :
    separate A g m k u v = separate A g m k v u := by
  let f (X Y : Finset Blk) := if Apart (Tch P.L) Y X then
    v.val Y 0 * u.val X 0 * hole A g m k (Y ∪ X) else 0
  have hL : (2:ℝ) ≤ (P.L:ℝ)^5 := (by norm_num : (2:ℝ) ≤ 8).trans (eight P)
  have h₁ := (weight_sum hx u zero_le_two hL).1
  have h₂ := (weight_sum hy v zero_le_two hL).1
  have hs : Summable (Function.uncurry f) := by
    refine Summable.of_norm_bounded (h₁.mul_of_nonneg h₂ (weight_nn zero_le_two u)
      (weight_nn zero_le_two v)) ?_
    rintro ⟨X,Y⟩
    have he : f X Y = v.val Y 0 * u.val X 0 * separatedWeight A g m k Y X := by
      unfold f separatedWeight; split <;> simp
    change ‖f X Y‖ ≤ weightAt 2 u X * weightAt 2 v Y
    rw [he]
    by_cases hu : u.val X 0 = 0
    · simp [hu,weightAt]
    by_cases hv : v.val Y 0 = 0
    · simp [hv,weightAt]
    have h := separated_bound H hε hl k (anchored_zero v hv).1.2 (anchored_zero u hu).1.2
    rw [norm_mul,norm_mul,weightAt,weightAt]
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖v.val Y 0‖ * ‖u.val X 0‖)).trans_eq
      (by ring)
  rw [separate_eq,separate_eq]
  refine hs.tsum_comm.trans (tsum_congr fun X => tsum_congr fun Y => ?_)
  have he : Apart (Tch P.L) Y X ↔ Apart (Tch P.L) X Y :=
    ⟨apart_symm (fun _ _ => tch_symm),apart_symm (fun _ _ => tch_symm)⟩
  unfold f; rw [he,union_comm Y X,mul_comm (v.val Y 0)]

end EndPoint
namespace Frame
open EndPoint Volume
variable (F : Frame A g m C B) (hε : EndPoint.Small P ε) (hl : Limits A g m)
    (hy : y.lev = 0) {j : E3 → ℝ}

include F hε hl hy in
theorem collects_zero (k : ℕ) (Y : RealAt A y) (hY : Y.val.val = unitMark A g m k {y})
    (w : A.RealV) {t : ℝ} (hw : Spare w.val t) :
    Collects g m k 0 j Y w := by
  have hb : EndPoint.Level {y} := by simpa [EndPoint.Level] using hy
  obtain ⟨z,hz,_⟩ := collect_spare F.critical (y := Δ₀) rfl (Wick.single_poly P.L hy)
    F.small F.units (Or.inl rfl) w hw hw.even (mem_union_right _ (mem_singleton_self Δ₀)) k
  have he := contact_terminal F.critical hε hl (x := Δ₀) rfl rfl k hb w.val hz
  rw [hz] at he
  rw [Collects,pairValue,pairRead,endpointPair_eq,separate_comm F.critical hε hl rfl hy,
    unit_merge F.critical hε hl hy rfl k hb hY w.val,Complex.sub_re,finalValue,Initial.propagate,
    Nat.add_zero,he,sub_add_cancel]
  rfl

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
