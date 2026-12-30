import ConformalPhi4.WardBlockSourcePair

/-! A bound for a shifted response with a fixed box, uniform in all locations and large periods. -/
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
local instance (priority := high) responseDecayEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
open FluctuationLaw Wick
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)

variable {H : Sm} {j : E3 → ℝ} {q l : ℕ} {S : Finset Blk} {hH : CompactPath H}
    (hq : 29 ≤ q+3) (hS : IsPoly P.L 0 S) (h : Confined S H) (hj : Located S j)

def postBound (A : D.Dynamics P ε) (l : ℕ) (S : Finset Blk) (H : Sm)
    (j : E3 → ℝ) (b : ℝ) :=
  let e := largeReg (2*P.κ) (restrictSmooth 6 (by decide) S H)
  let r := unitPrice ((P.L:ℝ)^5) (1/54) S.card
  twoBudget A l j (e*r) b + oneBudget A l j (e*(b*r))

def payoffDen (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (S : Finset Blk)
    (hH : CompactPath H) (j : E3 → ℝ) (q : ℕ) :=
  (payoff₁ A g m q l n j (shifted hH (unitSeed A g m n S) (sideAt P.L q l))).re

omit [NeZero P.L] in
lemma at_shift {w : Sequence} {t : Site a} (ht : At t (w a)) (hH : CompactPath H) :
    At t (shifted hH w a) := by
  intro Y hn; funext ψ; exact congrFun (ht _ hn) _

include hc room rt he hS h hj in
theorem read_decay (n l : ℕ) {s : Blk} (hs : s ∈ S) (b : ℝ) :
    ∀ᶠ q in atTop, let a := sideAt P.L q l
      ∀ (v : Activities a) (t : Site a), NormBound A P.κ v b → At t v → ∀ d : ℕ,
      Spans (lastSite P.L q l (residue a s)) (lastSite P.L q l t) d →
      2^d * ‖centeredRead A q l h.compact j (density₀ a A g m n) (density₁ a A g m n 0 v)‖ ≤
        postBound A l S H j b / |payoffDen A g m n l S h.compact j q| := by
  have ht : Tendsto (fun q => sideAt P.L q l) atTop atTop :=
    tendsto_atTop_mono (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos q l)) tendsto_id
  filter_upwards [ht.eventually (wrap_cost (by linarith [P.κp] : 0 ≤ 2*P.κ) h hS.2),
    eventually_ge_atTop 26] with q hW hq
  intro a v t hv ht d hd
  have hq' : 29 ≤ q+3 := by omega
  have ha := hq'.trans (sideAt_ge P.odd.pos q l)
  let w := asFamily v
  have hw : w a = v := asFamily_eq _
  rw [← hw] at hv ht ⊢
  have hn := unit_norm room.toRoom ha hc n hS
  have hm := join_norm (w := w) room.toRoom ha hc n hS hv ht
  have hu := hn.shift (wrap_periodic h.compact) hW
  have hz := hm.shift (wrap_periodic h.compact) hW
  have h₁ := (unit_carries A g m n S (a := a)).wrap h.compact
  have h₂ := (join_carries A g m n S w (a := a)).wrap h.compact
  have h₃ := at_shift (w := joinSeed A g m n S w) (joined_at A g m n S ht) h.compact
  have h₄ := payoff_pair_decay hc room rt he hq' n hj hu hv.double h₁ (h₁ s hs) ht hd
  have h₅ := payoff_single_decay hc room rt he hq' n hj hz h₂ (h₂ s hs) h₃ hd
  rw [read_payoff hc room rt he hq' hS h hj n hv ht]
  unfold centeredPay
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add h₄ h₅

def upSite (L : ℕ) [NeZero L] (a : ℕ) [NeZero a] :
    (i : ℕ) → Site (longSide L a i) → Site a
  | 0, y => y
  | i+1, y => upSite L a i (parent (longSide L a i) L y)

def freeBudget (A : D.Dynamics P ε) : ℕ → ℝ → ℝ
  | 0, b => b
  | i+1, b => freeBudget A i (markBound P (markScale A 0) b 0)

include hc ha room he in
theorem cascade_cost {i : ℕ} (k : ℕ) {w : Activities (longSide P.L a i)}
    {t : Site (longSide P.L a i)} {b : ℝ} (hw : NormBound A P.κ w b) (ht : At t w) :
    NormBound A P.κ (cascade A g m a i k w) (freeBudget A i b) ∧
    At (upSite P.L a i t) (cascade A g m a i k w) := by
  induction i generalizing k b with
  | zero => exact ⟨hw,ht⟩
  | succ i ih =>
    have h₁ := torusOne_bound room (ha.trans (longSide_ge P a i)) he hc k
      (located_zero ∅).1 (supports_nothing _) hw.double ht
    exact ih (k+1) h₁ (at_one ht _ _ _ _ _)

end
end ConformalPhi4.Volume
