import ConformalPhi4.Volume.FrontRatio

/-! The single-source identity, starting at time n, for any cutoff law. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm} [NeZero P.L] {l : ℕ}

lemma gibbs_bulk (A : D.Dynamics P ε) (g m : ℝ) (n l q : ℕ) (f : Limit.Test) (φ : Sm) :
    (gibbs D (scalingDimension ε) g m (DCutoff.side P.L (n+l) q) (frontSource A n f) φ : ℂ) =
      sourced A n f (bulkF A g m 0) (wide P.L q n l) φ := by
  rw [sourced,bulkF_zero,show (wide P.L q n l:ℝ) = _ from sideAt_fine P.odd.pos q n l,
    gibbs,Real.exp_add,Complex.ofReal_mul,mul_comm]

omit [NeZero P.L] in
theorem single_formula (room : ∀ A : D.Dynamics P ε, MarkRoom A)
    (rt : ∀ A : D.Dynamics P ε, TerminalRoom A) (he : P.A*ε ≤ P.cL) :
    Limit.SingleFormula D P ε := by
  intro A g m hg hc n l f hf B hb hB H hs ν hν
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  choose γ hγ using fun q => D.exists_gaussian (scalingDimension ε) P.odd.pos (n+l) q
  let W := fun q φ => (gibbs D (scalingDimension ε) g m
    (DCutoff.side P.L (n+l) q) (frontSource A n f) φ : ℂ)
  have hi : ∀ᶠ q in atTop, Integrable (W q) (γ q) := Eventually.of_forall fun q =>
    (gibbs_integrable P.odd.pos hg (hγ q) m _ (front_bc A n hf)).ofReal
  have h := confined_shift A hB hs
  have ht := after_single (room A) (rt A) he hc n l hb h (located_test hf hB)
  have hz := (front_bulk (room A) he hc n).limit (room A) he hc hg hf hs h.compact hγ hi
    (Eventually.of_forall fun q φ _ => gibbs_bulk A g m n l q f φ) ht
  rw [leading_eq A n l hf] at hz
  have hr := (Complex.continuous_re.tendsto _).comp hz
  simp only [Complex.re_ofReal_mul] at hr
  refine hr.congr fun q => ?_
  rw [(cut_laplace P.odd.pos hg (hν q) (hγ q) hf).2]
  dsimp only [W,Function.comp_apply,frontSource]
  rw [integral_complex_ofReal,← Complex.ofReal_div,Complex.ofReal_re]

end
end ConformalPhi4.Volume
