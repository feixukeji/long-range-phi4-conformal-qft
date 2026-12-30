import ConformalPhi4.WardBlockTransport

/-! A scalar multiple of the background stays a scalar multiple after further shells. -/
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
local instance (priority := high) persistenceEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
open FluctuationLaw Wick
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)


variable {ι τ : Type} [Fintype ι] [Fintype τ]
    {u : ι → Activities a} {v : τ → Activities a} {c : ℂ}

def Balance (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ)
    (u : ι → Activities a) (v : τ → Activities a) (c : ℂ) :=
  ∀ φ ∈ periodicSet a, (∑ i, density₁ a A g m k 0 (u i) φ) =
    (∑ j, density₁ a A g m k 0 (v j) φ) + c*density₀ a A g m k φ

include hc room he ha in
lemma Balance.next {k : ℕ} {u : ι → Activities (a*P.L)} {v : τ → Activities (a*P.L)}
    (h : Balance A g m k u v c) (hu : ∀ i, Rooted A (u i)) (hv : ∀ i, Rooted A (v i)) :
    Balance A g m (k+1) (fun i => torusOne a A g m k 0 (u i))
      (fun i => torusOne a A g m k 0 (v i)) c := by
  intro ψ hψ
  let V := fun φ => ∑ i, density₁ (a*P.L) A g m k 0 (v i) φ
  let W := density₀ (a*P.L) A g m k
  let U := fun φ => ∑ i, density₁ (a*P.L) A g m k 0 (u i) φ
  have h₁ := integrates_sum hc ha hψ room he u k hu
  have h₂ := integrates_sum hc ha hψ room he v k hv
  have h₀ := int₀ ha hc k room.triple he hψ
  have h₃ := density₀_step ha hc k room.triple he hψ
  have eq : shellEval A ψ U =ᵐ[lawAt A a] fun ζ => shellEval A ψ V ζ + c*shellEval A ψ W ζ := by
    filter_upwards [(lawAt_spec A a).2.2.2.2] with ζ hζ
    rw [side_shell (by omega : 3 ≤ a),← Nat.cast_mul] at hζ
    simp only [shellEval,blend,pow_one]
    exact h _ (down_add_periodic hψ hζ ε)
  have H := integral_congr_ae eq
  rw [integral_add h₂.1 (h₀.const_mul _),integral_const_mul] at H
  change integrate P.L (scalingDimension ε) (lawAt A a) U ψ =
    integrate P.L (scalingDimension ε) (lawAt A a) V ψ + c*integrate P.L (scalingDimension ε) (lawAt A a) W ψ at H
  rw [h₁.2,h₂.2,h₃,mul_left_comm c,← mul_add] at H
  exact mul_left_cancel₀ (show vacuum a A g m k ≠ 0 from Slice.total_ne _) H

include hc room he ha in
theorem Balance.transport {i k : ℕ}
    {u : ι → Activities (longSide P.L a i)} {v : τ → Activities (longSide P.L a i)}
    (h : Balance A g m k u v c) (hu : ∀ j, Rooted A (u j)) (hv : ∀ j, Rooted A (v j)) :
    Balance A g m (k+i) (fun j => cascade A g m a i k (u j))
      (fun j => cascade A g m a i k (v j)) c := by
  induction i generalizing k with
  | zero => exact h
  | succ i ih =>
    have ha' := ha.trans (longSide_ge P a i)
    rw [show k+(i+1) = k+1+i by omega]
    exact ih (h.next hc ha' room he hu hv) (fun j => (hu j).step hc ha' room he k)
      (fun j => (hv j).step hc ha' room he k)

def responseMarks (A : D.Dynamics P ε) (g m : ℝ) (a : ℕ) [NeZero a] (k i : ℕ)
    (x : A.Tangent) (v : Sequence) (j : Site (longSide P.L a i)) :=
  cascade A g m a i k (torusDerivative A g m k (sectionCell j) x v _)

include hc room he ha in
lemma responseMarks_rooted {b : ℝ} (F : Dynamics.Frame A g m C B)
    (k i : ℕ) (hx : ‖x‖ ≤ 1/10) {v : Sequence}
    (hw : NormBound A P.κ (v (longSide P.L a i)) b) (j : Site (longSide P.L a i)) :
    Rooted A (responseMarks A g m a k i x v j) :=
  (physical_rooted hx (ha.trans (longSide_ge P a i)) room F hw k j).cascade hc ha room he k

include hx room he ha in
theorem responseMarks_balance (F : Dynamics.Frame A g m C B) (k i : ℕ)
    (hy : ‖F.critical.tangent k x‖ ≤ 1/10) :
    Balance A g m (k+1+i)
      (responseMarks A g m a k (i+1) x (chartVelocity A g m k x))
      (responseMarks A g m a (k+1) i (F.critical.tangent k x) (localVelocity A g m k x))
      (vacuumVelocity A g m k x (longSide P.L a i)) := by
  let d := longSide P.L a i
  let y := F.critical.tangent k x
  have hd : 29 ≤ d := ha.trans (longSide_ge P _ _)
  have hl : 29 ≤ d*P.L := hd.trans (Nat.le_mul_of_pos_right _ P.odd.pos)
  let u := fun j => torusOne d A g m k 0 (inputMark A g m k x j)
  let v := fun j : Site d => torusDerivative A g m (k+1) (sectionCell j) y
    (localVelocity A g m k x) d
  have h : Balance A g m (k+1) u v (vacuumVelocity A g m k x d) :=
    fun _ hψ => torus_balance_local hx hd hψ room he F k
  have hh := chartField_bound (a := d*P.L) (r := d*P.L/3) (by omega) (F.critical.dotK_regular k x)
    (dotK_support A g m k x) _ (dotKPrice_pos A).le (F.critical.dotK_large F.small hx k)
  have hU (j : Site (d*P.L)) : Rooted A (u j) :=
    (physical_rooted hx hl room F (v := chartVelocity A g m k x) hh k j).step F.critical hd room he k
  have hv : ‖y‖ ≤ 1/10 → ∀ j, Rooted A (v j) :=
    fun hy j => physical_rooted hy hd room F (localVelocity_bound F.critical hx hd room k) (k+1) j
  exact h.transport F.critical ha room he hU (hv hy)

end
end ConformalPhi4.Volume
