import ConformalPhi4.Point.MovingStep

/-! 任意点的奇标记沿父块路径推进。所有小覆盖的修正系数
也由同一标量轨道控制。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical FSp Volume EndPoint Initial
open Dynamics.Frame
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B a : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {F : Frame A g μ C B} {n : ℕ} {y : Blk} {z : E3}

def location (P : Plan N) (z : E3) : ℕ → E3
  | 0 => z
  | i+1 => (P.L:ℝ)⁻¹ • location P z i

lemma location_eq (P : Plan N) (z : E3) (i : ℕ) :
    location P z i = ((P.L:ℝ)^i)⁻¹ • z := by
  induction i with
  | zero => simp [location]
  | succ i ih => rw [location,ih,smul_smul,pow_succ,mul_inv_rev]

lemma LinearSite.cap (s : LinearSite A g μ n y z) :
    A.combined s.mark ≤ readPrice P .linear := by
  refine max_le (s.ref.trans (le_max_left ..)) (le_trans ?_ (le_max_right ..))
  exact (mul_le_mul_of_nonneg_right (by nlinarith [A.S.small.range.1,A.S.small.range.2] :
    ε^2 ≤ ε) (apply_nonneg _ _)).trans s.size

structure MovingPath (F : Frame A g μ C B) (y : Blk) (z : E3) where
  site : ∀ i : ℕ, LinearSite A g μ i (anchorAt P.L y i) (location P z i)
  v : ∀ i, MovingState (site i)
  initial : v 0 = MovingState.start (site 0)
  exact_step : ∀ i, (v i).Step (v (i+1)) C B

theorem moving_path (G : F.Context U) (wide : PointWide P)
    (hy : y.lev = 0) (hz : z ∈ cube y.pos) : Nonempty (MovingPath F y z) := by
  have hp (i : ℕ) : location P z i ∈ cube (anchorAt P.L y i).pos := by
    rw [location_eq]; exact anchor_cube P.odd hz i
  let s := fun i => Classical.choice (linear_site F (anchor_level P.L hy i) (hp i) i)
  let p := fun i (w : MovingState (s i)) =>
    Classical.choose (w.step_exists G wide (s (i+1)))
  let v := Nat.rec (motive := fun i => MovingState (s i)) (MovingState.start (s 0)) p
  exact ⟨⟨s,v,rfl,fun i => Classical.choose_spec ((v i).step_exists G wide (s (i+1)))⟩⟩

namespace MovingPath
variable (u : MovingPath F y z)

def amp (i : ℕ) := (u.v i).amp
def cost (i : ℕ) := A.combined (u.v i).rest

lemma zero : u.amp 0 = 1 ∧ u.cost 0 = 0 := by
  rw [amp,cost,u.initial,MovingState.start]
  exact ⟨rfl,combined_zero ..⟩

lemma orbit (hg : PointGap P C B ε) :
    Point.OddOrbit (Wick.rate P.L ε .linear) (pointLoss P B ε)
      (columnPrice P C B .linear * ε) (ε^(1/3:ℝ)) u.amp u.cost := by
  refine ⟨hg.1,fun i => combined_nn _,fun i => ?_,fun i => (u.exact_step i).bound⟩
  unfold amp
  rw [(u.exact_step i).scalar,add_sub_cancel_left]
  exact (abs_sum_le_sum_abs _ _).trans (u.exact_step i).costs

lemma amplitude_bound (hg : PointGap P C B ε) {K : ℝ} (hK : 0 ≤ K)
    (ht : ∀ i, ε^(1/3:ℝ) * |u.amp i| ≤ u.cost i + K*(Wick.rate P.L ε .linear)^i)
    (n : ℕ) :
    let b := Wick.rate P.L ε .linear
    let t := (3*K)/ε^(1/3:ℝ)
    Anchored.size (u.v n).value ≤ ((t * readPrice P .linear + 2*K) / ε^2) * b^n ∧
      ∑ X ∈ Flow.sm P.L (anchorAt P.L y n), |(u.v n).coeff X| ≤ K*b^(n+1) := by
  intro b t
  have hb : 0 < b := hg.1.pos
  have horb := u.orbit hg
  have hh : b/2 ≤ b := by linarith
  have h₁ : |u.amp n| ≤ t*b^n := by
    have h := horb.control hK hh ht n
    rw [u.zero.2,zero_add] at h
    exact h
  have h₂ : u.cost n ≤ 2*K*b^n := by
    have h := horb.rest_bound hK hh ht n
    rw [u.zero.2,zero_add] at h
    exact h
  constructor
  · have he := A.S.small.range.1
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    refine (le_max_right _ _).trans (le_trans (combined_add ..) ?_)
    rw [combined_smul,Real.norm_eq_abs,add_mul,mul_right_comm t]
    exact add_le_add (mul_le_mul h₁ (u.site n).cap (combined_nn _) ((abs_nonneg _).trans h₁)) h₂
  refine (u.exact_step n).costs.trans
    ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ b/8)).trans ?_)
  rw [pow_succ]
  nlinarith only [show 0 ≤ K * b^n * b by positivity]

end MovingPath
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
