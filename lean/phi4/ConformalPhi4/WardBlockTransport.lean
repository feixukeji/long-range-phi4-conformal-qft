import ConformalPhi4.WardBlockUniform

/-! Polynomially many sites in each torus, with an arbitrary source-free prefix. -/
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
local instance (priority := high) velocityTransportEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
open FluctuationLaw Wick
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)


variable (F : Dynamics.Frame A g m C B)
include hx ha hφ room he in
theorem torus_balance_local (k : ℕ) :
    shellMarks A g m k x a φ =
      torusSum A g m (k+1) (F.critical.tangent k x) (localVelocity A g m k x) φ a +
        vacuumVelocity A g m k x a * density₀ a A g m (k+1) φ := by
  rw [torus_balance hx ha hφ F room he]
  refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
  rw [density₁,density₁,torusDerivative_eval,torusDerivative_eval]
  have hw : atField (updatedVelocity A g m k x a) φ =
      atField (localVelocity A g m k x a) φ :=
    funext fun Y => (localVelocity_eq F.critical hx ha hφ room k Y).symm
  rw [hw]

def Rooted (A : D.Dynamics P ε) (w : Activities a) :=
  (∃ b, NormBound A P.κ w b) ∧ ∃ i, At i w

variable {w : Activities (a*P.L)} {b : ℝ}

omit [NeZero P.L] in
lemma Rooted.control {w : Activities a} (hw : Rooted A w) : Controlled (2*P.κ) w := by
  obtain ⟨_,h⟩ := hw.1
  exact h.double.controlled

omit [NeZero a] [NeZero P.L] in
lemma supports_nothing (w : Activities (a*P.L)) : SupportsSource a P.L w 0 :=
  fun _ _ _ h => False.elim (h rfl)

include hc ha room he in
lemma Rooted.step (n : ℕ) (hw : Rooted A w) : Rooted A (torusOne a A g m n 0 w) := by
  obtain ⟨⟨_,hh⟩,i,hi⟩ := hw
  refine ⟨⟨_,torusOne_bound room ha he hc n (located_zero ∅).1
    (supports_nothing w) hh.double hi⟩,parent a P.L i,?_⟩
  intro Y hY
  funext ψ
  exact Slice.linear_at _ _ _ (weight_at A ψ 0 hi) _ hY

include ha room hx F in
lemma physical_rooted {v : Sequence} (hv : NormBound A P.κ (v a) b)
    (k : ℕ) (j : Site a) :
    Rooted A (torusDerivative A g m k (sectionCell j) x v a) := by
  have h₁ := pinned_norm (F.critical.dotCell_good F.small hx k (y := sectionCell j) rfl)
    rfl F.critical room.toRoom ha k
  have h₂ := pinned_norm (good_empty A (sectionCell j)) rfl F.critical room.toRoom ha k
  exact ⟨⟨_,(h₁.minus h₂).plus (weightedRoot_bound hv (sectionCell j))⟩,_,
    torusDerivative_carries A g m k (sectionCell j) x v _ (mem_singleton_self _)⟩

def longSide (L a : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => longSide L a i * L

lemma longSide_eq (L a i : ℕ) : longSide L a i = a * L^i := by
  induction i <;> simp_all [longSide,pow_succ,mul_assoc]

lemma longSide_ge (P : Plan N) (a i : ℕ) : a ≤ longSide P.L a i := by
  rw [longSide_eq]; exact Nat.le_mul_of_pos_right _ (pow_pos P.odd.pos i)

instance longSideNe (L a i : ℕ) [NeZero L] [NeZero a] : NeZero (longSide L a i) :=
  ⟨by rw [longSide_eq]; exact (Nat.mul_pos (NeZero.pos a) (pow_pos (NeZero.pos L) i)).ne'⟩

def cascade (A : D.Dynamics P ε) (g m : ℝ) (a : ℕ) [NeZero a] :
    (i : ℕ) → ℕ → Activities (longSide P.L a i) → Activities a
  | 0, _, w => w
  | i+1, k, w => cascade A g m a i (k+1) (torusOne (longSide P.L a i) A g m k 0 w)

include hc room he ha in
theorem Rooted.cascade {i : ℕ} (k : ℕ) {w : Activities (longSide P.L a i)}
    (hw : Rooted A w) : Rooted A (Volume.cascade A g m a i k w) := by
  induction i generalizing k with
  | zero => exact hw
  | succ i ih =>
    rw [Volume.cascade]
    exact ih _ (hw.step hc (ha.trans (longSide_ge P _ _)) room he k)

variable {ι : Type} [Fintype ι] (u : ι → Activities (a*P.L))

include hc room he ha hφ in
lemma integrates_sum (k : ℕ) (hu : ∀ i, Rooted A (u i)) :
    let W := fun ψ => ∑ i, density₁ (a*P.L) A g m k 0 (u i) ψ
    Integrable (shellEval A φ W) (lawAt A a) ∧
      integrate P.L (scalingDimension ε) (lawAt A a) W φ =
        vacuum a A g m k * ∑ i, density₁ a A g m (k+1) 0 (torusOne a A g m k 0 (u i)) φ := by
  intro W
  let G := fun i => shellEval A φ (density₁ (a*P.L) A g m k 0 (u i))
  have hi (i) (_ : i ∈ univ) : Integrable (G i) (lawAt A a) := by
    obtain ⟨_,ht⟩ := (hu i).2
    exact int₁ ha hc k room.triple he hφ (hu i).control (located_zero ∅).1 (supports_nothing _) ht
  refine ⟨integrable_finsetSum univ hi,?_⟩
  change (∫ ζ, ∑ i, G i ζ ∂lawAt A a) = _
  rw [integral_finsetSum univ hi,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨_,ht⟩ := (hu i).2
  have h := density₁_step ha hc k room.triple he hφ (hu i).control
    (located_zero ∅).1 (supports_nothing _) ht
  rw [next_zero,gain_zero,one_mul] at h
  exact h

end
end ConformalPhi4.Volume
