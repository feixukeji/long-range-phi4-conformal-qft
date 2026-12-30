import ConformalPhi4.WardBlockPayoff

/-! The separated pair never sees the shift of the second insertion. -/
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
local instance (priority := high) sourcePairEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
open FluctuationLaw Wick
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)

variable {H : Sm} {j : E3 → ℝ} {q l : ℕ} {S : Finset Blk} {hH : CompactPath H}
    (hq : 29 ≤ q+3) (hS : IsPoly P.L 0 S) (h : Confined S H) (hj : Located S j)
variable {w : Sequence}

lemma joined_at (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (S : Finset Blk)
    {i : Site a} (hi : At i (w a)) :
    At i (joinSeed A g m n S w a) := by
  intro X hx
  funext ψ
  rw [joinSeed,joinAt]
  refine sum_eq_zero fun Y hy => ?_
  rw [atField,hi Y (fun h => hx ((mem_powerset.mp hy) h))]
  simp

include h in
theorem split_unshifted (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ)
    (hl : Local (w a)) (ψ : Sm) :
    dressed h.compact j a (density₁ a A g m n 0 (w a)) ψ =
      density₂ a A g m n j (shifted h.compact (unitSeed A g m n S) a) (w a) ψ +
      density₁ a A g m n j (shifted h.compact (joinSeed A g m n S w) a) ψ := by
  rw [dressed,split_pair A g m n h ψ j w]
  rw [density₂,density₂]
  refine congrArg (· + _) (congrArg (Complex.exp (smearSource j ψ : ℂ) * ·) ?_)
  unfold Pair insertTwo
  refine sum_congr rfl fun Y _ => ?_
  by_cases hy : Disjoint (project a S) Y
  · exact congrArg (· * _) (hl.off h hy ψ)
  have hz : (∑ X ∈ univ.powerset.filter (Apart Adj Y),
      atField (shifted h.compact (unitSeed A g m n S) a) ψ X *
      gOut Adj univ (siteWeight a A g m n ψ)
        (atField (torusK A g m n a) ψ) (Y ∪ X)) = 0 := by
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hy
    refine sum_eq_zero fun X hx => mul_eq_zero_of_left ?_ _
    exact by_contra fun hn => (mem_filter.mp hx).2 i hj i
      (unit_contains (show unitSeed A g m n S a X (ψ+wrap a h.compact) ≠ 0 from hn) hi) (adj_refl i)
  exact (mul_eq_zero_of_right _ hz).trans (mul_eq_zero_of_right _ hz).symm

omit [NeZero P.L] in
lemma gainAll_real (A : D.Dynamics P ε) (q l : ℕ) (j : E3 → ℝ) :
    ∃ t : ℝ, t ≠ 0 ∧ gainAll A q l j = (t:ℂ) := by
  induction l generalizing j with
  | zero => exact ⟨1,one_ne_zero,Complex.ofReal_one.symm⟩
  | succ r ih =>
    obtain ⟨t,ht,he⟩ := ih (nextSource P.L (scalingDimension ε) j)
    rw [gainAll,gain,he,← Complex.ofReal_ofNat,← Complex.ofReal_div,
      ← Complex.ofReal_exp,← Complex.ofReal_mul]
    exact ⟨_,mul_ne_zero (Real.exp_pos _).ne' ht,rfl⟩

def centeredPay (A : D.Dynamics P ε) (g m : ℝ) (q l n : ℕ) (j : E3 → ℝ)
    (u v w : Activities (sideAt P.L q l)) :=
  let t := payoff₁ A g m q l n j u
  (payoff₂ A g m q l n j u v - t * payoff₁ A g m q l n 0 v + payoff₁ A g m q l n j w) / t.re

include hc room rt he hq hS h hj in
theorem read_payoff (n : ℕ) {b : ℝ} {y : Site (sideAt P.L q l)}
    (hb : NormBound A P.κ (w (sideAt P.L q l)) b) (hy : At y (w (sideAt P.L q l))) :
    let a := sideAt P.L q l
    centeredRead A q l h.compact j (density₀ a A g m n)
      (density₁ a A g m n 0 (w a)) =
      centeredPay A g m q l n j (shifted h.compact (unitSeed A g m n S) a)
        (w a) (shifted h.compact (joinSeed A g m n S w) a) := by
  intro a
  let u := shifted h.compact (unitSeed A g m n S) a
  let v := shifted h.compact (joinSeed A g m n S w) a
  let Z := run A q l (density₀ a A g m n)
  have ha := hq.trans (sideAt_ge P.odd.pos q l)
  have ht : IsPoly P.L 0 {sectionCell y} := single_poly _ rfl
  have hx : Carries (w a) {sectionCell y} := by
    intro t hm; rw [mem_singleton.mp hm,section_residue]; exact hy
  have hu := unit_norm room.toRoom ha hc n hS
  have hv := join_norm (w := w) room.toRoom ha hc n hS hb hy
  have h₁ := route₂ rt hc hq room.triple he l n hS ht hj
    (shift_control hu h.compact) hb.double.controlled ((unit_carries _ _ _ _ _).wrap _) hx
  have h₂ := route₁ rt hc hq room.triple he l n hS hj (shift_control hv h.compact)
    ((join_carries _ _ _ _ _ w).wrap _)
  have h₃ := (h₁.add h₂).congr (G := dressed h.compact j a (density₁ a A g m n 0 (w a)))
    (fun ψ _ => (split_unshifted h A g m n j hb.1 ψ).symm)
  have h₄ := run₁ rt hc hq room.triple he l n hS hj (shift_control hu h.compact)
    ((unit_carries _ _ _ _ _).wrap _)
  have h₅ := run₁ rt hc hq room.triple he l n ht (located_zero _) hb.double.controlled hx
  rw [gainAll_zero,one_mul] at h₅
  have h₆ : dressed h.compact j a (density₀ a A g m n) = density₁ a A g m n j u :=
    funext fun ψ => split_single A g m n h ψ j
  obtain ⟨t,ht,heq⟩ := gainAll_real A q l j
  dsimp only [centeredRead,centeredPay]
  rw [h₆,h₄,h₅,h₃.value,(route₀ hc hq room.triple he n l).value,heq,Complex.re_ofReal_mul,
    Complex.ofReal_mul]
  have hne := vacAll_ne rt hc hq n l
  by_cases hz : (payoff₁ A g m q l n j u).re = 0
  · rw [hz,Complex.ofReal_zero,mul_zero,div_zero,div_zero]
  have hn := Complex.ofReal_ne_zero.mpr ht
  have hm := Complex.ofReal_ne_zero.mpr hz
  field_simp
  ring

end
end ConformalPhi4.Volume
