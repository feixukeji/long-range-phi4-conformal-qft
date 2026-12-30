import ConformalPhi4.WardBlockPersistence

/-! Each member of either finite sum can be tested against the actual shifted source. -/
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
local instance (priority := high) testSourceEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
open FluctuationLaw Wick
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)

variable {H : Sm} {j : E3 → ℝ} {q l : ℕ} {S : Finset Blk} {hH : CompactPath H}
    (hq : 29 ≤ q+3) (hS : IsPoly P.L 0 S) (h : Confined S H) (hj : Located S j)

def SingleTest (A : D.Dynamics P ε) (q l : ℕ) (G : Sm → ℂ) :=
  Route A q l G (run A q l G)

def ReadableAt (A : D.Dynamics P ε) (q l : ℕ) (hH : CompactPath H)
    (j : E3 → ℝ) (G : Sm → ℂ) :=
  SingleTest A q l G ∧ SingleTest A q l (dressed hH j (sideAt P.L q l) G)

omit [NeZero P.L] in
lemma Route.test {G : Sm → ℂ} {v : ℂ} (hr : Route A q l G v) : SingleTest A q l G := by
  rw [SingleTest,hr.value]; exact hr

def asFamily (w : Activities a) : Sequence :=
  fun b _ => if e : a = b then e ▸ w else 0

lemma asFamily_eq (w : Activities a) : asFamily w a = w := by simp [asFamily]

omit [NeZero P.L] in
lemma Carries.wrap {w : Sequence} (hw : Carries (w a) S) (hH : CompactPath H) :
    Carries (shifted hH w a) S := by
  intro b hb Y hn
  funext ψ
  exact congrFun (hw b hb Y hn) _

omit [NeZero P.L] in
lemma shift_control {w : Sequence} {b : ℝ} (hw : NormBound A P.κ (w a) b)
    (hH : CompactPath H) : Controlled (2*P.κ) (shifted hH w a) :=
  (hw.shift (wrap_periodic hH)
    (fun X => reg_mono (by linarith [P.κp] : 0 ≤ 2*P.κ) (subset_univ X) _)).controlled

include hc hq room rt he hS h hj

theorem readable_bulk (n l : ℕ) :
    ReadableAt A q l h.compact j (density₀ (sideAt P.L q l) A g m n) := by
  have ha := hq.trans (sideAt_ge P.odd.pos q l)
  have hw := unit_norm room.toRoom ha hc n hS
  refine ⟨(route₀ hc hq room.triple he n l).test,?_⟩
  have hr := route₁ rt hc hq room.triple he l n hS hj (shift_control hw h.compact)
    ((unit_carries _ _ _ _ _).wrap _)
  exact (hr.congr fun ψ _ => (split_single A g m n h ψ j).symm).test

theorem readable_mark (n l : ℕ) {W : Activities (sideAt P.L q l)}
    (hw : Rooted A W) :
    ReadableAt A q l h.compact j (density₁ (sideAt P.L q l) A g m n 0 W) := by
  let a := sideAt P.L q l
  have ha := hq.trans (sideAt_ge P.odd.pos q l)
  obtain ⟨⟨b,hb⟩,y,hy⟩ := hw
  let w := asFamily W
  have hv : w a = W := asFamily_eq W
  have hz : IsPoly P.L 0 {sectionCell y} := single_poly _ rfl
  have hx : Carries (w a) {sectionCell y} := by
    intro t ht; rw [mem_singleton.mp ht,section_residue,hv]; exact hy
  rw [← hv] at hb hy ⊢
  have hu := unit_norm room.toRoom ha hc n hS
  have ht := join_norm (w := w) room.toRoom ha hc n hS hb hy
  have hr := route₂ rt hc hq room.triple he l n hS hz hj (shift_control hu h.compact)
    (shift_control (w := w) hb h.compact) ((unit_carries _ _ _ _ _).wrap _) (hx.wrap _)
  have ht' := route₁ rt hc hq room.triple he l n hS hj (shift_control ht h.compact)
    ((join_carries _ _ _ _ _ w).wrap _)
  refine ⟨(route₁ rt hc hq room.triple he l n hz (located_zero _) hb.double.controlled hx).test,?_⟩
  exact ((hr.add ht').congr fun ψ _ => (split_pair A g m n h ψ j w).symm).test

omit hc hq room rt he hS h hj [NeZero P.L] in
lemma SingleTest.sum {ι : Type} [Fintype ι] {G : ι → Sm → ℂ} (hw : ∀ i, SingleTest A q l (G i)) :
    Route A q l (fun ψ => ∑ i, G i ψ) (∑ i, run A q l (G i)) := by
  suffices ∀ s : Finset ι, Route A q l (fun ψ => ∑ i ∈ s, G i ψ)
      (∑ i ∈ s, run A q l (G i)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    clear hw
    induction l with
    | zero => rfl
    | succ l ih =>
      exact ⟨fun ψ _ => integrable_zero _ _ _, ih.congr fun _ _ => by simp [integrate]⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact Route.add (hw i) ih

end
end ConformalPhi4.Volume
