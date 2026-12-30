import ConformalPhi4.WardBareOdd

/-! The comparison observable for the derivative of the bare
potential needs no vacuum subtraction by field parity. -/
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

lemma odd_read {v : A.V y} (h : Parity A (PairPlan.sign true) v.val) (g m : ℝ) (k : ℕ) :
    terminal A g m k v.val = 0 := by
  unfold terminal terminalSum
  refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro X
  have he := h X 0
  rw [neg_zero,PairPlan.sign,if_pos rfl,neg_one_mul] at he
  have h₀ : (2:ℂ) * v.val X 0 = 0 := by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he
  rw [(mul_eq_zero.mp h₀).resolve_left (by norm_num),zero_mul]

include G hy hs in
theorem Context.no_odd (hp : Parity A (PairPlan.sign true) u.val.val) (n l : ℕ) :
    finalValue A g m n l 0 u.val.val = 0 := by
  obtain ⟨V,_,_,he⟩ := G.unmarked hy hp hs n
  rw [finalValue,← he,odd_read (V.parity l),Complex.zero_re]

include G hy hs in
theorem Context.odd_subtraction (hp : Parity A (PairPlan.sign true) u.val.val) (n l : ℕ) :
    finalValue A g m n l 0 (propagate A g m 0 0 u.val.val n) = 0 := by
  obtain ⟨V,he,hv⟩ := G.marched hy hp hs n
  rw [← he]
  exact G.no_odd (anchor_level _ hy n) hv (V.parity 0) n l

include G in
theorem Context.derivative_subtraction (n l : ℕ) (x : R3) :
    finalValue A g m n l 0 (propagate A g m 0 0
      (derivativeData A g m (bareAnchor P.L n x) ((P.L:ℝ)^n • x.ofLp)) n) = 0 := by
  obtain ⟨v,hv,hp,ht⟩ := F.derivative_input rfl (bare_cube P.L n x)
  rw [← hv]
  exact G.odd_subtraction rfl ht hp n l

lemma bare_variance (A : D.Dynamics P ε) :
    variance₀ A = D.P (scalingDimension ε) 0 1 0 := by
  rw [variance₀,A.wick]; rfl

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
