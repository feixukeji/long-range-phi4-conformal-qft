import ConformalPhi4.WardEarlyJoined
import ConformalPhi4.WardInitialPoint

/-! The contact correction translated by the initial displacement,
followed to the actual terminal scale. -/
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
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
variable {R M : ℝ} {r : ℕ} {f : Test}
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    (hc : initialBudget D U M T r ≤ K)
    (hε : EndPoint.Small P ε) (hl : Limits A g m)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)

include F I cuts h room hu hs hT hf hr ht hc in
theorem shift_joined {x : R3} (hx : x.ofLp ∈ cube y.pos) (hy : y.lev = 0)
    (hK' : prefixPrice D U M T r * reachPrice r ≤ K)
    (n t : ℕ) (v : RealAt A y) {a : ℝ} (ha : 0 ≤ a)
    (hv : Volume.large A 0 1 P.κ v.val.val ≤ ENNReal.ofReal a) :
    let b := K * a * Abstract.reach P.L ‖x‖ 0
    Abstract.Joined K σ ρ₀ 0 t b b
      (terminal A g m (n+t)
        (propagate A g m n (f ∘ euclid) (firstJoin A g m n r f v.val) t)).re := by
  intro b
  let d := clearance P.L r x 0
  have hgap : d = 0 ∨ BlockGap (blocks r) {y} d :=
    region_gap P.odd (by have := P.L180; omega) hx r 0
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := hu.mode.2.trans (pow_le_one₀ A.S.small.range.1.le hε')
  obtain ⟨_,hb,_,w,hw,hw'⟩ := first_join F.critical hu.source.small F.units h₀ hf hr hy n v.val
    hgap (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv)
  have hp := start_pos D P M r
  let W := startPrice D P M r * (2:ℝ)^(-d/2) * a
  have hh : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal W := by
    unfold W
    rw [hw,ENNReal.ofReal_mul (by positivity : 0 ≤ startPrice D P M r * (2:ℝ)^(-d/2))]
    exact hb.trans (mul_le_mul_of_nonneg_left hv zero_le)
  have hr' : RealData (values w) := by
    rw [hw]
    exact fun X φ => contact_real (B₀ := blocks r) F.critical n (w := v.val.val) v.property X _
  have hj := (encloses_blocks hr hf.1).located hf.compact
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hc
  have h₃ : (P.L:ℝ)^(0+(r+1)) ≤ K := by rw [zero_add]; exact (le_max_left _ _).trans h₂
  have h₄ : Volume.Input A (2*P.κ) (regionAt P.L (blocks r) 0) w := hw'
  have hj' := F.early_joined I cuts h room hu hs hT h₁ hj ht h₄ hr'
    (by unfold W; positivity) hh n t (Nat.succ_pos r) (by omega) h₃
  have he : earlyPrice U T (r+1) * W ≤ b := by
    have hR := reach_bound P.odd.pos r 0 x 0 (by omega)
    have hq : 0 ≤ Abstract.reach P.L ‖x‖ 0 := by unfold Abstract.reach; positivity
    have he' := earlyPrice_pos U T (r+1)
    calc
      _ ≤ earlyPrice U T (r+1) * (startPrice D P M r * (reachPrice r * Abstract.reach P.L ‖x‖ 0) * a) := by
        unfold W d; gcongr
      _ = prefixPrice D U M T r * reachPrice r * a * Abstract.reach P.L ‖x‖ 0 := by
        unfold prefixPrice earlyPrice; ring
      _ ≤ b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' ha) hq
  rw [hw] at hj'
  exact hj'.mono he he

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
