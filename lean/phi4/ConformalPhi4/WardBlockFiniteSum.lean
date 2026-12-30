import ConformalPhi4.WardBlockReadout

/-! Testing the entire torus after an arbitrary number of additional shells. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} 
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) torusSumEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
open FluctuationLaw Wick
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)

variable {H : Sm} {j : E3 → ℝ} {q l : ℕ} {S : Finset Blk} {hH : CompactPath H}
    (hq : 29 ≤ q+3) (hS : IsPoly P.L 0 S) (h : Confined S H) (hj : Located S j)
variable {ι τ : Type} [Fintype ι] [Fintype τ]
    {u : ι → Sm → ℂ} {v : τ → Sm → ℂ} {Z : Sm → ℂ} {c : ℂ}

omit [NeZero P.L] in
theorem run_equality (hu : ∀ i, SingleTest A q l (u i)) (hv : ∀ i, SingleTest A q l (v i))
    (hZ : SingleTest A q l Z)
    (eq : ∀ ψ ∈ periodicSet (sideAt P.L q l), (∑ i, u i ψ) = (∑ i, v i ψ) + c*Z ψ) :
    (∑ i, run A q l (u i)) = (∑ i, run A q l (v i)) + c*run A q l Z := by
  have h₁ := SingleTest.sum hu
  have h₂ := (SingleTest.sum hv).add (Route.mul hZ c)
  exact (h₁.congr eq).value.symm.trans h₂.value

def centeredRead (A : D.Dynamics P ε) (q l : ℕ)
    (hH : CompactPath H) (j : E3 → ℝ) (Z G : Sm → ℂ) : ℂ :=
  let test := dressed hH j (sideAt P.L q l)
  let R := fun X => run A q l X / run A q l Z
  (R (test G) - R (test Z) * R G) / (R (test Z)).re

theorem centeredRead_sum (hu : ∀ i, ReadableAt A q l hH j (u i))
    (hv : ∀ i, ReadableAt A q l hH j (v i)) (hZ : ReadableAt A q l hH j Z)
    (hz : run A q l Z ≠ 0)
    (eq : ∀ ψ ∈ periodicSet (sideAt P.L q l), (∑ i, u i ψ) = (∑ i, v i ψ) + c*Z ψ) :
    (∑ i, centeredRead A q l hH j Z (u i)) = ∑ i, centeredRead A q l hH j Z (v i) := by
  have h₁ := run_equality (fun i => (hu i).1) (fun i => (hv i).1) hZ.1 eq
  have h₂ := run_equality (fun i => (hu i).2) (fun i => (hv i).2) hZ.2 (c := c) (by
    intro ψ hψ
    have hp : ψ+wrap (sideAt P.L q l) hH ∈ periodicSet (sideAt P.L q l) :=
      fun x z => congrArg₂ (· + ·) (hψ x z) (wrap_periodic hH x z)
    simp only [dressed,← mul_sum,eq _ hp,mul_add,mul_left_comm c])
  simp only [centeredRead,← sum_div,sum_sub_distrib,← mul_sum,h₁,h₂]
  congr 1
  rw [add_div,add_div (∑ _, run _ _ _ _),mul_div_cancel_right₀ _ hz]
  ring

def siteRead (A : D.Dynamics P ε) (g m : ℝ) (q l k i : ℕ)
    (hH : CompactPath H) (j : E3 → ℝ) (x : A.Tangent) (v : Sequence)
    (y : Site (longSide P.L (sideAt P.L q l) i)) :=
  let a := sideAt P.L q l
  (centeredRead A q l hH j (density₀ a A g m (k+i))
    (density₁ a A g m (k+i) 0 (responseMarks A g m a k i x v y))).re

def fullRead (A : D.Dynamics P ε) (g m : ℝ) (q l k i : ℕ)
    (hH : CompactPath H) (j : E3 → ℝ) (x : A.Tangent) (v : Sequence) :=
  ∑ y, siteRead A g m q l k i hH j x v y

include hx room rt he hq hS h hj in
theorem fullRead_step (F : Dynamics.Frame A g m C B) (l k i : ℕ)
    (hy : ‖F.critical.tangent k x‖ ≤ 1/10) :
    fullRead A g m q l k (i+1) h.compact j x (chartVelocity A g m k x) =
    fullRead A g m q l (k+1) i h.compact j (F.critical.tangent k x) (localVelocity A g m k x) := by
  let a := sideAt P.L q l
  have ha := hq.trans (sideAt_ge P.odd.pos q l)
  have hl := ha.trans (longSide_ge P a i)
  have hl' := ha.trans (longSide_ge P a (i+1))
  have hh := chartField_bound (a := longSide P.L a (i+1)) (r := longSide P.L a (i+1)/3)
    (by omega) (F.critical.dotK_regular k x)
    (dotK_support A g m k x) _ (dotKPrice_pos A).le (F.critical.dotK_large F.small hx k)
  have h₁ := responseMarks_rooted F.critical ha room he F k (i+1) hx
    (v := chartVelocity A g m k x) hh
  have h₂ := responseMarks_rooted F.critical ha room he F (k+1) i hy
    (v := localVelocity A g m k x) (localVelocity_bound F.critical hx hl room k)
  have hv := readable_bulk F.critical room rt he hq hS h hj (k+1+i) l
  have hn : run A q l (density₀ a A g m (k+1+i)) ≠ 0 := by
    rw [(route₀ F.critical hq room.triple he (k+1+i) l).value]
    exact vacAll_ne rt F.critical hq _ _
  have ht := centeredRead_sum
    (fun y => readable_mark F.critical room rt he hq hS h hj (k+1+i) l (h₁ y))
    (fun y => readable_mark F.critical room rt he hq hS h hj (k+1+i) l (h₂ y))
    hv hn (responseMarks_balance hx ha room he F k i hy)
  simp only [fullRead,siteRead,show k+(i+1) = k+1+i by omega,← Complex.re_sum,ht]

end
end ConformalPhi4.Volume
