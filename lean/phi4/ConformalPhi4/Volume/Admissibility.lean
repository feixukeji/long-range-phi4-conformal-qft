import ConformalPhi4.Volume.Stability

/-! Closure at scalar level, for any fixed finite volume. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Polymer Classical

local instance (priority := high) admissEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {r : Sm → ℝ} {K J : Sm → Activities (a*P.L)} {j : E3 → ℝ}

def Parametric (a L : ℕ) (K : Sm → Activities (a*L)) :=
  ∀ (β : Type) [MeasurableSpace β] (u : β → Sm) (X), Sees u X →
    ∀ Y, Y.image (parent a L) ⊆ X →
      Measurable fun t : β × Sm => K (u t.1) Y t.2

structure ProductInput (a : ℕ) (A : D.Dynamics P ε) (r : Sm → ℝ)
    (K : Sm → Activities (a*P.L)) : Prop where
  bound : NoiseBound a A r K
  localize : NoiseLocal a P.L K
  meas : Parametric a P.L K

omit [NeZero a] [NeZero P.L] in
lemma ProductInput.add (hk : ProductInput a A r K) (hj : ProductInput a A r J) :
    ProductInput a A r (K+J) :=
  ⟨hk.bound.add hj.bound,fun φ Y => Subring.add_mem _ (hk.localize φ Y) (hj.localize φ Y),
    fun β _ u X h Y hy => (hk.meas β u X h Y hy).add (hj.meas β u X h Y hy)⟩

def SupportsSource (a L : ℕ) (w : Activities (a*L)) (j : E3 → ℝ) :=
  ∀ Y, w Y ≠ 0 → Inside j (region L (Y.image (parent a L)))

lemma Controlled.unweighted {w : Activities (a*P.L)} (hw : Controlled (2*P.κ) w)
    (hr : ∀ ζ, 1 ≤ r ζ) :
    ProductInput a A r (fun φ => inNoise (L := P.L) ε φ w) :=
  ⟨hw.noise_bound hr,fun φ => hw.1.noise P.odd ε φ,fun _ _ _ _ hu _ hy =>
    hw.1.eval (hu.down_add P.odd ε hy)⟩

lemma Controlled.with_source {w : Activities (a*P.L)} (hw : Controlled (2*P.κ) w)
    (hj : Ward1.BC j) (hs : SupportsSource a P.L w j)
    (hr : ∀ ζ, ‖normalized (lawAt A a) j ζ‖ ≤ r ζ) :
    ProductInput a A r (fun φ => weighted A a j φ w) := by
  refine ⟨hw.weighted_bound hr,?_,?_⟩
  · intro φ Y
    by_cases hy : w Y = 0
    · have hz : inNoise (L := P.L) ε φ w Y = 0 := funext fun ζ => by rw [inNoise,hy]; rfl
      simp only [weighted,hz,mul_zero]; exact Subring.zero_mem _
    exact Subring.mul_mem _ (normalized_local _ hj (hs Y hy)) (hw.1.noise P.odd ε φ Y)
  · intro β _ u X hu Y hy
    have hm : Measurable (normalized (lawAt A a) j) :=
      ((FluctuationLaw.smearSource_measurable hj).complex_ofReal.sub_const _).cexp
    exact (hm.comp measurable_snd).mul (hw.1.eval (hu.down_add P.odd ε hy))

variable (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ)
    (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)

include ha h H in
theorem ProductInput.admissible (hk : ProductInput a A r K) (hr : HasPowers (lawAt A a) r)
    {φ : Sm} (hp : φ ∈ periodicSet a) :
    (actual a A g m n φ).Admissible (lawAt A a) (K φ) :=
  Volume.admissible (by omega) h n (lawAt_spec A a) H hr hk.bound hk.localize hp

include ha h H he in
theorem ProductInput.output (hk : ProductInput a A r K) (hr : HasPowers (lawAt A a) r) :
    Controlled P.κ (fun X φ => (actual a A g m n φ).output (lawAt A a) (K φ) X) := by
  have := (lawAt_spec A a).1
  refine ⟨local_of_parametric _ ?_,output_growth ha h n (lawAt_spec A a) H hr hk.bound hk.localize he⟩
  exact fun β _ u X hu => actual_meas A g m n hu (k := K ∘ u) (hk.meas β u X hu)

omit [NeZero a] [NeZero P.L] in
lemma powers_one (A : D.Dynamics P ε) (a : ℕ) : HasPowers (lawAt A a) (fun _ => 1) := by
  have := (lawAt_spec A a).1
  exact ⟨fun _ => zero_le_one,fun _ => integrable_const _⟩

include h H he
theorem torusK_controlled (ha : 29 ≤ a) : Controlled P.κ (torusK A g m n a) := by
  induction n generalizing a with
  | zero =>
    rw [torusK_zero]
    exact ⟨fun _ => Subring.zero_mem _,fun _ => Growth.zero _ _⟩
  | succ n ih =>
    have hu := (ih (a := a*P.L) (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))).mono
      (by linarith [P.κp] : P.κ ≤ 2*P.κ)
    rw [torusK]
    exact (hu.unweighted (A := A) (r := fun _ => 1) (fun _ => le_rfl)).output
      ha h n H he (powers_one A a)

include ha in
theorem torusK_admissible (law : ShellLaw D (scalingDimension ε) a P.L γ)
    {φ : Sm} (hp : φ ∈ periodicSet a) :
    (actual a A g m n φ).Admissible γ (inNoise (L := P.L) ε φ (torusK A g m n (a*P.L))) := by
  have hu := (torusK_controlled h n H he (a := a*P.L)
    (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))).mono (by linarith [P.κp] : P.κ ≤ 2*P.κ)
  rw [law.unique (lawAt_spec A a)]
  exact (hu.unweighted (A := A) (r := fun _ => 1) (fun _ => le_rfl)).admissible
    ha h n H (powers_one A a) hp

end
end ConformalPhi4.Volume
