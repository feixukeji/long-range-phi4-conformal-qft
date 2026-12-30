import ConformalPhi4.Volume.FineShift

/-! Integrate the first n shells while holding the last-scale field fixed. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm} [NeZero P.L] {φ : Sm}

abbrev Cylinder := ∀ a : ℕ, [NeZero a] → Sm → ℂ

def emptyVac (A : D.Dynamics P ε) (g m : ℝ) (q : ℕ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | i, l+1 => vacuum (sideAt P.L q l) A g m i * emptyVac A g m q (i+1) l

theorem emptyVac_ne (A : D.Dynamics P ε) (g m : ℝ) (q i l : ℕ) : emptyVac A g m q i l ≠ 0 := by
  induction l generalizing i with
  | zero => rw [emptyVac]; exact one_ne_zero
  | succ l ih =>
    rw [emptyVac,vacuum]
    exact mul_ne_zero (Slice.total_ne _) (ih _)

omit [NeZero P.L] in
lemma shrink_zero (A : D.Dynamics P ε) (φ : Sm) : shrink A 0 φ = φ := by
  apply Subtype.ext
  funext x
  simp [shrink]

omit [NeZero P.L] in
lemma shrink_succ (A : D.Dynamics P ε) (l : ℕ) (φ : Sm) :
    shrink A (l+1) φ = down P.L ε (shrink A l φ) := by
  apply Subtype.ext
  funext x
  simp only [shrink,scl_apply,down,pow_succ,Real.mul_rpow (pow_nonneg (Nat.cast_nonneg P.L) l)
    (Nat.cast_nonneg _),smul_smul,mul_inv]
  ring

omit [NeZero P.L] in
lemma shrink_period (A : D.Dynamics P ε) (hp : φ ∈ periodicSet ↑(q+3:ℕ)) (l : ℕ) :
    shrink A l φ ∈ periodicSet (sideAt P.L q l) := by
  induction l with
  | zero => rw [shrink_zero]; exact hp
  | succ l ih => rw [shrink_succ,sideAt,Nat.cast_mul]; exact down_periodic P.odd.pos ih ε

omit [NeZero P.L] in
lemma early_step (A : D.Dynamics P ε) {l : ℕ} (hp : φ ∈ periodicSet ↑(q+3:ℕ))
    {F G : Sm → ℂ} {x c : ℂ}
    (hr : Route A q l (fun ζ => G (shrink A l φ + ζ)) x)
    (hi : ∀ ψ ∈ periodicSet (sideAt P.L q l), Integrable (shellEval A ψ F) (shells A q l))
    (he : ∀ ψ ∈ periodicSet (sideAt P.L q l),
      integrate P.L (scalingDimension ε) (shells A q l) F ψ = c * G ψ) :
    Route A q (l+1) (fun ζ => F (shrink A (l+1) φ + ζ)) (c*x) := by
  have hm (ψ : Sm) :
      shellEval A ψ (fun ζ => F (shrink A (l+1) φ + ζ)) =
        shellEval A (shrink A l φ + ψ) F := by
    funext ζ
    simp only [shellEval,blend,shrink_succ,pow_one,down,map_add,add_assoc]
  have hs (ψ) (hψ : ψ ∈ periodicSet (sideAt P.L q l)) :
      shrink A l φ + ψ ∈ periodicSet (sideAt P.L q l) :=
    fun x z => congrArg₂ (· + ·) (shrink_period A hp l x z) (hψ x z)
  refine hr.advance c (fun ψ hψ => (hm ψ).symm ▸ hi _ (hs ψ hψ)) ?_
  exact fun ψ hψ => (congrArg (fun u : Sm → ℂ => ∫ ζ, u ζ ∂shells A q l) (hm ψ)).trans (he _ (hs ψ hψ))

def early (A : D.Dynamics P ε) (q n : ℕ) (F : Cylinder) (φ : Sm) (ζ : Sm) :=
  F (sideAt P.L q n) (shrink A n φ + ζ)

def bulkF (A : D.Dynamics P ε) (g m : ℝ) (i : ℕ) : Cylinder :=
  fun a _ => density₀ a A g m i

def insertF (A : D.Dynamics P ε) (g m : ℝ) (i : ℕ) (w : Sequence) : Cylinder :=
  fun a _ => density₁ a A g m i 0 (w a)

variable (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    (ha : 29 ≤ q+3) (hp : φ ∈ periodicSet ↑(q+3:ℕ))
include room he hc ha hp

theorem early_bulk (i l : ℕ) :
    Route A q l (early A q l (bulkF A g m i) φ)
      (emptyVac A g m q i l * density₀ (q+3) A g m (i+l) φ) := by
  induction l generalizing i with
  | zero =>
    rw [Route,early,emptyVac,one_mul,shrink_zero,add_zero]; rfl
  | succ l ih =>
    have h₀ := ha.trans (sideAt_ge P.odd.pos q l)
    rw [emptyVac,mul_assoc,show i+(l+1)=i+1+l by omega]
    refine early_step A hp (F := density₀ (sideAt P.L q l * P.L) A g m i)
      (G := density₀ (sideAt P.L q l) A g m (i+1)) (ih (i+1))
      (fun _ h => int₀ h₀ hc i room.triple he h) (fun _ h => density₀_step h₀ hc i room.triple he h)

end
end ConformalPhi4.Volume
