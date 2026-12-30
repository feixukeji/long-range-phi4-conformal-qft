import ConformalPhi4.Volume.Copies

/-! Transport the periodic B9 integral and B11 extraction to the autonomous
law, without having to choose a global section for the whole torus. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS Polymer Extraction Reblock Classical

lemma extr_subset {ι R : Type*} [CommRing R] {T : ι → ι → Prop} {K H : Finset ι → R}
    {Λ : Finset ι} {v : ι → R} {f fi : Finset ι → ι → R} {A : Finset (Finset ι)}
    {X : Finset ι} (h : ∀ Y ⊆ X, H Y = K Y) :
    extr T Λ v H f fi A X = extr T Λ v K f fi A X := by
  unfold extr Extraction.act
  refine sum_congr rfl fun C hc => ?_
  have he : ∏ Y ∈ C.toLeft, Kt T v H f A Y = ∏ Y ∈ C.toLeft, Kt T v K f A Y := by
    refine prod_congr rfl fun Y hy => ?_
    have hn : Y ⊆ X := by
      intro z hz
      rw [← (mem_filter.mp hc).2]
      exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hy,hz⟩
    rw [Kt,Kt,h Y hn]
  rw [term,term,he]

variable {a : ℕ} [NeZero a] {X : Finset (Site a)} {f : Site a → Grid}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {γ : Measure Sm}

namespace Lift
local instance (priority := high) transferEq (n : ℕ) : DecidableEq (Site n) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] (h : Lift X f) (A : D.Dynamics P ε) (ha : 3 ≤ a)
  (law : ShellLaw D (scalingDimension ε) a P.L γ)
  {s : Slice a P.L} {K K' : Pol (a*P.L) (Sm → ℂ)} {p : Site (a*P.L) → Sm → ℂ}

include h ha law

theorem integrated (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y) (K' Y))
    (hp : ∀ i, parent a P.L i ∈ X → Copy P.L X f (s.p i) (p i))
    (Z : Finset (Site a)) (hz : Z ⊆ X) :
    s.integrated γ K Z = ({s with p := p} : Slice a P.L).integrated A.J.M.P K' Z := by
  unfold Slice.integrated 𝒮 Extraction.act
  refine sum_congr rfl fun C hc => ?_
  have ht := (mem_filter.mp hc).2
  have hk' (Y) (hy : Y ∈ C.toLeft) : Copy P.L X f (K Y) (K' Y) := by
    apply hk
    intro z hzy
    apply hz
    rw [← ht]
    exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hy,hzy⟩
  have hp' (i) (hi : i ∈ C.toRight) : Copy P.L X f (s.p i) (p i) := by
    apply hp
    apply hz
    rw [← ht]
    exact mem_biUnion.mpr ⟨_,mem_toRight.mp hi,mem_singleton_self _⟩
  have he := h.average A ha law ((Copy.prod _ hk').mul (Copy.prod _ hp'))
  rw [wgt,wgt]
  split
  · exact congrArg (· * _) he
  · rfl

/-- The normalization does not change in this comparison. -/
theorem output (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y) (K' Y))
    (hp : ∀ i, parent a P.L i ∈ X → Copy P.L X f (s.p i) (p i)) :
    s.output γ K X = ({s with p := p} : Slice a P.L).output A.J.M.P K' X := by
  unfold Slice.output
  exact congrArg (_ * ·) (extr_subset (h.integrated A ha law hk hp))

/-- No extra locality or convergence hypothesis on the periodic outputs is
needed to replace the noise law on any consistently liftable polymer. -/
theorem output_exists (hk : ∀ Y, K Y ∈ localRing P.L (Y.image (parent a P.L)))
    (hp : ∀ i, s.p i ∈ localRing P.L {parent a P.L i}) :
    ∃ (K' : Pol (a*P.L) (Sm → ℂ)) (p : Site (a*P.L) → Sm → ℂ),
      (∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y) (K' Y)) ∧
      (∀ i, parent a P.L i ∈ X → Copy P.L X f (s.p i) (p i)) ∧
      s.output γ K X = ({s with p := p} : Slice a P.L).output A.J.M.P K' X := by
  have E := shell_fluct ha P.odd.pos law
  have h₁ (Y) : ∃ g, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y) g := by
    by_cases hy : Y.image (parent a P.L) ⊆ X
    · obtain ⟨g,hg⟩ := h.copy (E.mono hy (hk Y))
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun he => (hy he).elim⟩
  have h₂ (i) : ∃ g, parent a P.L i ∈ X → Copy P.L X f (s.p i) g := by
    by_cases hi : parent a P.L i ∈ X
    · obtain ⟨g,hg⟩ := h.copy (E.mono (singleton_subset_iff.mpr hi) (hp i))
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun he => (hi he).elim⟩
  choose K' hK' using h₁
  choose p hp' using h₂
  exact ⟨K',p,hK',hp',h.output A ha law hK' hp'⟩

end Lift
end
end ConformalPhi4.Volume
