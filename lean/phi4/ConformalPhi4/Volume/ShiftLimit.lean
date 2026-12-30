import ConformalPhi4.Volume.ShiftSplit

/-! The complete post-shift identities at start time n. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {B C : Finset Blk} {H : Sm} {j : E3 → ℝ} {w : Sequence} {k : Data A}
open FluctuationLaw

def dressed (hH : CompactPath H) (j : E3 → ℝ) (a : ℕ) [NeZero a] (F : Sm → ℂ) (φ : Sm) :=
  Complex.exp (smearSource j φ : ℂ) * F (φ + wrap a hH)

def after (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (hH : CompactPath H)
    (j : E3 → ℝ) (F : ∀ a : ℕ, [NeZero a] → Sm → ℂ) (q : ℕ) :=
  let a := sideAt P.L q l
  run A q l (dressed hH j a (F a)) / run A q l (density₀ a A g m n)

def unitData (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk) (H : Sm) :=
  Limit.move A H (Limit.unitMark A g m n B)

def combined (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (B : Finset Blk) (H : Sm)
    (j : E3 → ℝ) (k : Data A) :=
  series A g m n l j (unitData A g m n B H) (Limit.move A H k) +
  Limit.terminal A g m (n+l) (propagate A g m n j (Limit.move A H (Limit.contact A g m n B k)) l)

variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)
  (hc : A.Critical g m) (n l : ℕ) (hb : IsPoly P.L 0 B) (h : Confined B H) (hj : Located B j)
include room rt he hc hb h hj

theorem after_single :
    Tendsto (after A g m n l h.compact j (fun a _ => density₀ a A g m n)) atTop
      (𝓝 (Complex.exp ((quadratic j (band A l):ℂ)/2) *
        Limit.terminal A g m (n+l) (propagate A g m n j (unitData A g m n B H) l))) := by
  have hu := (unit_before room.toRoom hc n hb).shift h hb.2
  refine (run_single_limit room rt he hc n l hu hj).congr fun q => ?_
  exact congrArg (fun F => run A q l F / run A q l (density₀ (sideAt P.L q l) A g m n))
    (funext fun φ => (split_single A g m n h φ j).symm)

theorem after_pair (hw : BeforeShift A C w k) :
    Tendsto (after A g m n l h.compact j (fun a _ => density₁ a A g m n 0 (w a))) atTop
      (𝓝 (Complex.exp ((quadratic j (band A l):ℂ)/2) * combined A g m n l B H j k)) := by
  have hu := (unit_before room.toRoom hc n hb).shift h hb.2
  have hv := hw.shift h hb.2
  have hr := (join_before room.toRoom hc n hb hw).shift h hb.2
  rw [combined,mul_add]
  refine ((run_pair_limit room rt he hc n l hu hv hj).add
    (run_single_limit room rt he hc n l hr hj)).congr' ?_
  filter_upwards [eventually_ge_atTop 26,hu.eventually_side l,hv.eventually_side l,
    hr.eventually_side l] with q hq h₁ h₂ h₃
  have ht : 29 ≤ q+3 := by omega
  have h₄ := route₂ rt hc ht room.triple he l n hu.poly hv.poly hj h₁.1 h₂.1 h₁.2 h₂.2
  have h₅ := route₁ rt hc ht room.triple he l n hr.poly hj h₃.1 h₃.2
  have ht' := (h₄.add h₅).congr (G := dressed h.compact j (sideAt P.L q l)
    (density₁ (sideAt P.L q l) A g m n 0 (w (sideAt P.L q l))))
      (fun φ _ => (split_pair A g m n h φ j w).symm)
  simp only [after,← add_div,h₄.value,h₅.value,ht'.value]

end
end ConformalPhi4.Volume
