import ConformalPhi4.Volume.SingleFormula
import ConformalPhi4.Volume.Observable

/-! The insertion identity with the contact correction at time n, the
separated pair, and every subsequent collision up to n+l. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm} [NeZero P.L] {l : ℕ} {v : Family A} {S : Finset Blk} {y : Blk}

lemma sourced_observable (g m : ℝ) (n l : ℕ) (f : Limit.Test) (hv : Input A P.κ {y} v)
    (hS : ∀ X, ¬ X ⊆ S → ∀ φ, values v X φ = 0) :
    ∀ᶠ q : ℕ in atTop, ∀ φ ∈ periodicSet (DCutoff.side P.L (n+l) q),
      Limit.observable A g m S (values v) φ *
        (gibbs D (scalingDimension ε) g m (DCutoff.side P.L (n+l) q) (frontSource A n f) φ:ℂ) =
      sourced A n f (insertF A g m 0 (advanced A g m v y 0)) (wide P.L q n l) φ := by
  have ht : Tendsto (fun q => wide P.L q n l) atTop atTop := tendsto_atTop_mono
    (fun q => (Nat.le_add_right q 3).trans (wide_ge (P := P) P.odd.pos _ _ _)) tendsto_id
  filter_upwards [ht.eventually (bare_observable g m hv hS)] with q hh φ hp
  have hφ : φ ∈ periodicSet (wide P.L q n l) := by
    rw [show (wide P.L q n l:ℝ) = _ from sideAt_fine P.odd.pos q n l]; exact hp
  rw [gibbs_bulk,sourced,sourced,hh φ hφ,mul_left_comm]

omit [NeZero P.L] in
lemma combined_inserted (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (f : Limit.Test) (B : Finset Blk)
    (H : Sm) (k : Data A) :
    (Real.exp (Limit.variance D (scalingDimension ε) P.L n l f / 2):ℂ) *
      combined A g m n l B H (f ∘ euclid) (propagate A g m 0 0 k n) =
      Limit.inserted A g m n l B f H k := by
  rw [combined,series,add_right_comm]
  rfl

omit [NeZero P.L] in
theorem insertion_formula (room : ∀ A : D.Dynamics P ε, MarkRoom A)
    (rt : ∀ A : D.Dynamics P ε, TerminalRoom A) (he : P.A*ε ≤ P.cL) :
    Limit.InsertionFormula D P ε := by
  intro A g m hg hc n l f hf B hb hB H hs y S k hk hS γ hγ Δ a j W hi
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have h := confined_shift A hB hs
  have hy : y ∈ ({y} : Finset Blk) := mem_singleton_self _
  have hu := bare_before (room A) he hc hk hy n
  have ht := after_pair (room A) (rt A) he hc n l hb h (located_test hf hB) hu
  have hz := (front_insert (room A) he hc hk hy n).limit (room A) he hc hg hf hs h.compact hγ hi
    (sourced_observable g m n l f hk hS) ht
  rw [leading_eq A n l hf,combined_inserted] at hz
  exact hz

end
end ConformalPhi4.Volume
