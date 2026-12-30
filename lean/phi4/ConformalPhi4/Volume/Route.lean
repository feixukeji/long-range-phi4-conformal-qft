import ConformalPhi4.Volume.DensityInt

/-! Integrability bookkeeping for sums of insertions. The period is
defined recursively here so that the types of successive site sets agree. -/
open MeasureTheory Filter
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Classical

def sideAt (L q : ℕ) : ℕ → ℕ
  | 0 => q+3
  | k+1 => sideAt L q k * L

lemma sideAt_eq (L q k : ℕ) : sideAt L q k = period L k q := by
  induction k with
  | zero => simp [sideAt,period]
  | succ k ih => rw [sideAt,ih,period_succ]

lemma sideAt_ge {L : ℕ} (hL : 1 ≤ L) (q k : ℕ) : q+3 ≤ sideAt L q k := by
  rw [sideAt_eq]; exact period_ge hL k q

instance sideAtNe (L q k : ℕ) [NeZero L] : NeZero (sideAt L q k) :=
  ⟨(lt_of_lt_of_le (by omega) (sideAt_ge (NeZero.pos L) q k)).ne'⟩

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε : ℝ} {A : D.Dynamics P ε} {q k : ℕ} {F G : Sm → ℂ} {x y : ℂ}

def shells (A : D.Dynamics P ε) (q i : ℕ) := lawAt A (sideAt P.L q i)

theorem shells_spec (A : D.Dynamics P ε) (q i : ℕ) :
    ShellLaw D (scalingDimension ε) (period P.L i q) P.L (shells A q i) := by
  rw [← sideAt_eq]; exact lawAt_spec A _

def run (A : D.Dynamics P ε) (q k : ℕ) (F : Sm → ℂ) :=
  descend P.L (scalingDimension ε) (shells A q) k F

def Route (A : D.Dynamics P ε) (q : ℕ) : ℕ → (Sm → ℂ) → ℂ → Prop
  | 0, F, x => F 0 = x
  | k+1, F, x =>
    (∀ φ ∈ periodicSet (sideAt P.L q k), Integrable (shellEval A φ F) (shells A q k)) ∧
    Route A q k (integrate P.L (scalingDimension ε) (shells A q k) F) x

theorem Route.value (h : Route A q k F x) : run A q k F = x := by
  induction k generalizing F with
  | zero => exact h
  | succ k ih => exact ih h.2

lemma shell_congr (A : D.Dynamics P ε)
    (he : ∀ ψ ∈ periodicSet (sideAt P.L q (k+1)), F ψ = G ψ)
    (φ : Sm) (hp : φ ∈ periodicSet (sideAt P.L q k)) :
    shellEval A φ F =ᵐ[shells A q k] shellEval A φ G := by
  have ha : 3 ≤ sideAt P.L q k := (show 3 ≤ q+3 by omega).trans (sideAt_ge P.odd.pos _ _)
  filter_upwards [(lawAt_spec A (sideAt P.L q k)).2.2.2.2] with ζ hz
  rw [side_shell ha,← Nat.cast_mul] at hz
  apply he
  rw [sideAt,blend,pow_one]
  exact down_add_periodic hp hz ε

theorem Route.congr (h : Route A q k F x)
    (he : ∀ ψ ∈ periodicSet (sideAt P.L q k), F ψ = G ψ) : Route A q k G x := by
  induction k generalizing F G with
  | zero => rw [Route,← he 0 (periodic_zero _)]; exact h
  | succ k ih =>
    rw [Route] at h ⊢
    refine ⟨fun φ hp => (h.1 φ hp).congr (shell_congr A he φ hp),ih h.2 ?_⟩
    exact fun φ hp => integral_congr_ae (shell_congr A he φ hp)

theorem Route.add (h : Route A q k F x) (h' : Route A q k G y) :
    Route A q k (fun ψ => F ψ + G ψ) (x+y) := by
  induction k generalizing F G with
  | zero => exact congrArg₂ (· + ·) (show F 0 = x from h) (show G 0 = y from h')
  | succ k ih =>
    rw [Route] at h h' ⊢
    refine ⟨fun φ hp => (h.1 φ hp).add (h'.1 φ hp),(ih h.2 h'.2).congr ?_⟩
    exact fun φ hp => (integral_add (h.1 φ hp) (h'.1 φ hp)).symm

theorem Route.mul (h : Route A q k F x) (c : ℂ) :
    Route A q k (fun ψ => c * F ψ) (c*x) := by
  induction k generalizing F with
  | zero => exact congrArg (c * ·) (show F 0 = x from h)
  | succ k ih =>
    rw [Route] at h ⊢
    refine ⟨fun φ hp => (h.1 φ hp).const_mul c,(ih h.2).congr ?_⟩
    exact fun φ _ => (integral_const_mul c (shellEval A φ F)).symm

theorem Route.advance (h : Route A q k F x) (c : ℂ) {G : Sm → ℂ}
    (hi : ∀ φ ∈ periodicSet (sideAt P.L q k), Integrable (shellEval A φ G) (shells A q k))
    (he : ∀ φ ∈ periodicSet (sideAt P.L q k),
      integrate P.L (scalingDimension ε) (shells A q k) G φ = c * F φ) :
    Route A q (k+1) G (c*x) :=
  ⟨hi,(h.mul c).congr fun φ hp => (he φ hp).symm⟩

end
end ConformalPhi4.Volume
