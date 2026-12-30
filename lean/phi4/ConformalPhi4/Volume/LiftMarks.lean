import ConformalPhi4.Volume.LiftStep

/-! Simultaneous lifting at all corners. The Gaussian source on the lifted side
is the one in MarkInput, with the variance of the autonomous fluctuation law. -/
open MeasureTheory ProbabilityTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS BMS.FluctuationLaw Classical

variable {a L : ℕ} {X : Finset (Site a)} {f : Site a → Grid}

lemma Copy.add {g g' k k' : Sm → ℂ} (hg : Copy L X f g g') (hk : Copy L X f k k') :
    Copy L X f (g+k) (g'+k') :=
  ⟨fun ζ hζ => congrArg₂ (· + ·) (hg.1 ζ hζ) (hk.1 ζ hζ),hg.2.add hk.2⟩

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {γ : Measure Sm} {j : E3 → ℝ}

lemma weight_normalized (A : D.Dynamics P ε) (j : E3 → ℝ) :
    weight A j = normalized A.J.M.P j := by
  funext ζ
  simp [weight,normalized,Source.factor,Complex.ofReal_exp]

theorem Lift.weight (h : Lift X f) (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (hj : Ward1.BC j) (hs : Inside j (liftedRegion P.L X f)) :
    Copy P.L X f (normalized γ j) (Volume.weight A j) := by
  have hm := smearSource_measurable hj
  have hv : Var[smearSource j;γ] = Var[smearSource j;A.J.M.P] := by
    rw [← variance_id_map hm.aemeasurable,source_distribution A ha law h hj hs,
      variance_id_map hm.aemeasurable]
  rw [weight_normalized]
  refine ⟨fun ζ _ => by rw [normalized,normalized,hv],?_⟩
  exact (((smear_local hj hs).complex_ofReal).sub_const _).cexp

local instance (priority := high) markEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable [NeZero a] [NeZero P.L] {s : Slice a P.L}
  {K H k k' l l' : Pol (a*P.L) (Sm → ℂ)} {p : Site (a*P.L) → Sm → ℂ}
  (h : Lift X f) (A : D.Dynamics P ε) (ha : 29 ≤ a)
  (law : ShellLaw D (scalingDimension ε) a P.L γ)
  (hK : ∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y) (H Y))
  (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (k Y) (k' Y))
  (hp : ∀ i, parent a P.L i ∈ X → Copy P.L X f (s.p i) (p i))
  (hj : Ward1.BC j) (hs : Inside j (liftedRegion P.L X f))
include h ha law hK hk hp hj hs

theorem Lift.markedStep :
    let t := ({s with p := p} : Slice a P.L)
    let Z := X.image (upper f)
    let w := fun Y => Volume.weight A j * k' Y
    s.linear γ K (fun Y => normalized γ j * k Y) X =
      t.onBlocks A.J.M.P (H+w) Z - t.onBlocks A.J.M.P H Z := by
  intro t Z w
  have hw (Y) (hy : Y.image (parent a P.L) ⊆ X) :
      Copy P.L X f ((K + fun Y => normalized γ j * k Y) Y) ((H+w) Y) :=
    (hK Y hy).add ((h.weight A (by omega) law hj hs).mul (hk Y hy))
  rw [Slice.linear,Pi.sub_apply,h.finiteStep A ha law hw hp,h.finiteStep A ha law hK hp]

theorem Lift.mergedStep (hl : ∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (l Y) (l' Y)) :
    let t := ({s with p := p} : Slice a P.L)
    let Z := X.image (upper f)
    let w := fun Y => Volume.weight A j * k' Y
    s.joint γ K (fun Y => normalized γ j * k Y) l X =
      t.onBlocks A.J.M.P (H+w+l') Z - t.onBlocks A.J.M.P (H+w) Z -
      t.onBlocks A.J.M.P (H+l') Z + t.onBlocks A.J.M.P H Z := by
  intro t Z w
  have hw (Y) (hy : Y.image (parent a P.L) ⊆ X) :
      Copy P.L X f ((K + fun Y => normalized γ j * k Y) Y) ((H+w) Y) :=
    (hK Y hy).add ((h.weight A (by omega) law hj hs).mul (hk Y hy))
  have h₁ (Y) (hy : Y.image (parent a P.L) ⊆ X) :
      Copy P.L X f ((K + (fun Y => normalized γ j * k Y) + l) Y) ((H+w+l') Y) :=
    (hw Y hy).add (hl Y hy)
  have h₂ (Y) (hy : Y.image (parent a P.L) ⊆ X) :
      Copy P.L X f ((K+l) Y) ((H+l') Y) := (hK Y hy).add (hl Y hy)
  simp only [Slice.joint,Pi.add_apply,Pi.sub_apply]
  rw [h.finiteStep A ha law h₁ hp,h.finiteStep A ha law hw hp,
    h.finiteStep A ha law h₂ hp,h.finiteStep A ha law hK hp]

end
end ConformalPhi4.Volume
