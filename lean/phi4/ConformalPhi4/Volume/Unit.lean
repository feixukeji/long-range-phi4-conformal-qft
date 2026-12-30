import ConformalPhi4.Volume.LocalSource

/-! The bare generating function is the unit insertion. The same extraction
is used for the numerator and denominator. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS BMS.FluctuationLaw Extraction Polymer Ins Classical

local instance (priority := high) unitSiteEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L] {D : DCutoff} {Δ g m : ℝ}
  {γ : Measure Sm} {j : E3 → ℝ}

def bareUnit (v : Site a → (Sm → ℂ)) (B X : Finset (Site a)) :=
  if X = B then ∏ i ∈ B, v i else 0

lemma bareUnit_marked (v : Site a → (Sm → ℂ)) (B : Finset (Site a)) :
    Marked v 0 (bareUnit v B) = Z v 0 := by
  have he : bareUnit v B = unitA Adj univ v 0 B := by
    funext X
    rw [unitA_split,bareUnit,eq_comm]
    refine add_eq_left.mpr ?_
    refine sum_eq_zero fun A hA => ?_
    obtain ⟨Y,hY⟩ := (mem_filter.mp hA).2.2
    exact mul_eq_zero_of_right _ (prod_eq_zero hY rfl)
  rw [he,unit]

omit [NeZero a] in
lemma bareUnit_at (v : Site a → (Sm → ℂ)) {B : Finset (Site a)} {x : Site a}
    (hx : x ∈ B) : At x (bareUnit v B) := by
  intro Y hy
  exact if_neg (fun (e : Y = B) => hy (e.symm ▸ hx))

lemma bareUnit_admissible (ha : 3 ≤ a) (hL : 1 < L) (ho : Odd L) (hg : 0 < g)
    (law : ShellLaw D Δ a L γ) (m : ℝ) (ψ : Sm) (F₀ F₁ : Finset (Site a) → Site a → ℂ)
    {B : Finset (Site (a*L))} (hb : B.Nonempty) (hj : Ward1.BC j)
    (hs : Inside j (region L (B.image (parent a L))))
    (hi : Integrable (normalized γ j) γ) :
    let s := Slice.initial a L D Δ g m ψ F₀ F₁
    s.Admissible γ (fun X => normalized γ j * bareUnit s.fine B X) := by
  have := law.1
  intro s
  obtain ⟨x,hx⟩ := hb
  have hu (i : Site (a*L)) : s.fine i ∈ localRing L {parent a L i} := by
    have he : s.fine i = fun ζ => bare g m (D.P Δ 0 1 0) (ψ+ζ) i :=
      funext fun ζ => Slice.initial_fine i ζ
    rw [he]
    exact bare_local ho _ _ _ _ _
  refine Slice.initial_mark ho hg (x := x) ?_ ?_ ?_
  · intro X hx'
    exact mul_eq_zero_of_right _ (bareUnit_at _ hx X hx')
  · intro X
    by_cases h : X = B
    · subst X
      rw [bareUnit,if_pos rfl]
      refine Subring.mul_mem _ (normalized_local _ hj hs) (Subring.prod_mem _ fun i hi => ?_)
      exact (shell_fluct ha hL.le law).mono
        (singleton_subset_iff.mpr (mem_image_of_mem (parent a L) hi)) (hu i)
    · rw [bareUnit,if_neg h,mul_zero]
      exact Subring.zero_mem _
  · intro X
    by_cases h : X = B
    · rw [bareUnit,if_pos h]
      refine hi.mul_of_top_left (finite_product B _ fun i _ => ?_)
      obtain ⟨C,hC⟩ := bare_bound hg m (D.P Δ 0 1 0) i
      refine memLp_top_of_bound (local_meas (hu i)).aestronglyMeasurable C
        (ae_of_all _ fun ζ => ?_)
      unfold s
      rw [Slice.initial_fine]
      exact hC _
    · rw [bareUnit,if_neg h,mul_zero]
      exact integrable_zero _ _ _

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}

theorem first_source (A : D.Dynamics P ε) (ha : 3 ≤ a) (hg : 0 < g)
    (law : ShellLaw D (scalingDimension ε) a P.L γ) (m : ℝ) (φ : Sm)
    (F₀ F₁ : Finset (Site a) → Site a → ℂ)
    {B : Finset (Site (a*P.L))} (hb : B.Nonempty) (hj : Ward1.BC j)
    {f : Site a → Grid} (hl : Lift (B.image (parent a P.L)) f)
    (hs : Inside j (liftedRegion P.L (B.image (parent a P.L)) f)) :
    letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
    let d := scalingDimension ε
    let s := Slice.initial a P.L D d g m (scl ((P.L:ℝ)^(-d)) (P.L:ℝ)⁻¹ φ) F₀ F₁
    let w := fun X => normalized γ j * bareUnit s.fine B X
    let b : ℂ := (Var[smearSource j;γ] : ℂ)/2
    (∫ ζ, Complex.exp (smearSource j (blend P.L 1 d (φ,ζ)) : ℂ) *
      (Real.exp (-D.V d g m (↑(a*P.L) : ℝ) (blend P.L 1 d (φ,ζ))) : ℂ) ∂γ) =
      Complex.exp (smearSource (nextSource P.L d j) φ : ℂ) * Complex.exp b *
      s.total * Marked s.coarse (s.output γ 0) (s.linear γ 0 w) := by
  have : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have := law.1
  intro d s w b
  have hs' : Inside j (region P.L (B.image (parent a P.L))) := by
    intro x hx
    obtain ⟨u,hu,ht⟩ := hs x hx
    exact ⟨f u,by rw [hl.sectionOn _ hu]; exact hu,ht⟩
  obtain ⟨h₁,h₂⟩ := periodic_source A ha law hl hj hs
  have hp : 1 < P.L := by exact_mod_cast P.L1
  have hi := bareUnit_admissible ha hp P.odd hg law m
    (scl ((P.L:ℝ)^(-d)) (P.L:ℝ)⁻¹ φ) F₀ F₁ hb hj hs' (normalized_integrable h₁ h₂)
  obtain ⟨x,hx⟩ := hb
  refine Eq.trans ?_ (source_step ha hp law (s := s) (Slice.initial_local P.odd)
    (Slice.initial_admissible P.odd hg) (bareUnit_at _ hx) hj φ (by rw [zero_add]; exact hi))
  rw [bareUnit_marked]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [s,d,Slice.initial_Z,blend,pow_one]

end
end ConformalPhi4.Volume
