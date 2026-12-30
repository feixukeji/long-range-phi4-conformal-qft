import ConformalPhi4.Volume.Early

/-! An early-stage identity holds at every periodic external field. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm} [NeZero P.L] {φ : Sm} {v : Family A} {y : Blk}

def advanced (A : D.Dynamics P ε) (g m : ℝ) (v : Family A) (y : Blk) (i : ℕ) : Sequence :=
  march A g m 0 0 (fun a => initialMark a A (values v) y) i

lemma advanced_step (A : D.Dynamics P ε) (g m : ℝ) (v : Family A) (y : Blk) (i : ℕ) :
    advanced A g m v y (i+1) = seqOne A g m i 0 (advanced A g m v y i) := by
  funext a _
  rw [advanced,march,sourceAt_zero,zero_add]; rfl

variable (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
   (hv : Input A P.κ B v) (hy : y ∈ B) (ha : 29 ≤ q+3) (hp : φ ∈ periodicSet ↑(q+3:ℕ))
include room he hc hv hy ha hp

theorem early_insert (i l : ℕ) :
    Route A q l (early A q l (insertF A g m i (advanced A g m v y i)) φ)
      (emptyVac A g m q i l * insertF A g m (i+l) (advanced A g m v y (i+l)) (q+3) φ) := by
  induction l generalizing i with
  | zero =>
    rw [Route,early,emptyVac,one_mul,shrink_zero,add_zero]; rfl
  | succ l ih =>
    let a := sideAt P.L q l
    have h₀ := ha.trans (sideAt_ge P.odd.pos q l)
    have h₁ := h₀.trans (Nat.le_mul_of_pos_right _ P.odd.pos)
    let w := advanced A g m v y i (a*P.L)
    obtain ⟨hu,hu'⟩ := march_bound room he hc 0 hv.1 (located_zero B)
      (w := fun a => initialMark a A (values v) y) (b := (large A 0 0 P.κ (values v)).toReal)
      (fun a _ _ => ⟨(initialMark_norm a hv hy).double,Carries.initial hv y⟩) i h₁
    have hw : Controlled (2*P.κ) w := by
      split at hu
      · exact hu.controlled
      exact hu.double.controlled
    have hj := located_zero (regionAt P.L B i)
    have hs := hu'.source P.odd hj
    have hx := hu' _ (region_root P.L hy i)
    rw [emptyVac,mul_assoc,show i+(l+1)=i+1+l by omega]
    refine early_step A hp (F := density₁ (a*P.L) A g m i 0 w)
      (G := insertF A g m (i+1) (advanced A g m v y (i+1)) a)
      (ih (i+1)) (fun _ h => int₁ h₀ hc i room.triple he h hw hj.1 hs hx) ?_
    intro ψ hψ
    have hh := density₁_step h₀ hc i room.triple he hψ hw hj.1 hs hx
    have hz : smearSource 0 = 0 := by ext; simp [smearSource]
    have hg : gain a A 0 = 1 := by simp [gain,hz,ProbabilityTheory.variance,ProbabilityTheory.evariance]
    rw [show nextSource P.L (scalingDimension ε) 0 = 0 by ext; simp [nextSource],
      show gain (sideAt P.L q l) A 0 = 1 from hg,one_mul] at hh
    rw [advanced_step]
    exact hh

def Front (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (F G : Cylinder) :=
  ∀ q, 29 ≤ q+3 → ∀ φ ∈ periodicSet ↑(q+3:ℕ),
    Route A q n (early A q n F φ) (emptyVac A g m q 0 n * G (q+3) φ)

omit hv hy ha hp in
theorem front_bulk (n : ℕ) : Front A g m n (bulkF A g m 0) (bulkF A g m n) := by
  intro q ha φ hp
  simpa only [zero_add,bulkF] using early_bulk room he hc ha hp 0 n

omit ha hp in
theorem front_insert (n : ℕ) :
    Front A g m n (insertF A g m 0 (advanced A g m v y 0))
      (insertF A g m n (advanced A g m v y n)) := by
  intro q ha φ hp
  simpa only [zero_add] using early_insert room he hc hv hy ha hp 0 n

omit room he hc hv hy ha hp in
theorem Front.integral {F G : Cylinder} (hr : Front A g m n F G) {a : ℕ} [NeZero a]
    (ha : 29 ≤ a) (hp : φ ∈ periodicSet a)
    (hg : D.Gaussian (scalingDimension ε) P.L n (a-3) γ)
    (hi : Integrable (fun ζ => F (sideAt P.L (a-3) n) (shrink A n φ + ζ)) γ) :
    (∫ ζ, F (sideAt P.L (a-3) n) (shrink A n φ + ζ) ∂γ) =
      emptyVac A g m (a-3) 0 n * G a φ := by
  obtain ⟨q,rfl⟩ : ∃ q, a = q+3 := ⟨a-3,by omega⟩
  simp only [Nat.add_sub_cancel] at hg hi ⊢
  have hd : 1 ≤ 2*scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  rw [integrate_all P.odd.pos hd (shells_spec A q) _ hg hi]
  exact (hr q ha φ hp).value

end
end ConformalPhi4.Volume
