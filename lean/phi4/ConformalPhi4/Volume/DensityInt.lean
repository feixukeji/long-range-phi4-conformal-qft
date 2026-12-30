import ConformalPhi4.Volume.Integrands

/-! Integrability of the marked integrands, so sums of propagated
mergers may be integrated term by term. -/
open MeasureTheory ProbabilityTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {j : E3 → ℝ} {φ : Sm} {x y : Site (a*P.L)} {w w' : Activities (a*P.L)}
  (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ)
  (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)
  (hp : φ ∈ periodicSet a) (hw : Controlled (2*P.κ) w) (hw' : Controlled (2*P.κ) w')
  (hj : Ward1.BC j) (hs : SupportsSource a P.L w j)
  (hx : At x w) (hy : At y w')

def shellEval (_A : D.Dynamics P ε) (φ : Sm) (F : Sm → ℂ) (ζ : Sm) :=
  F (blend P.L 1 (scalingDimension ε) (φ,ζ))

include ha h H he hp

theorem int₀ :
    Integrable (shellEval A φ (density₀ (a*P.L) A g m n)) (lawAt A a) := by
  have hl := lawAt_spec A a
  have hh := (torusK_admissible ha h n H he hl hp).integral (by omega) (by exact_mod_cast P.L1) hl
  have hf : shellEval A φ (density₀ (a*P.L) A g m n) =
      Z (actual a A g m n φ).fine (noiseK a A g m n φ) := by
    funext ζ; rw [Z_eval,fine_eq,shellEval,density₀,blend,pow_one]; rfl
  rw [hf]; exact hh

include hw hj hs hx

omit ha h H he hp hw hj hs hx [NeZero a] [NeZero P.L] in
lemma weight_at (A : D.Dynamics P ε) (φ : Sm) (j : E3 → ℝ) (hx : At x w) :
    At x (weighted A a j φ w) := by
  intro Y hy; funext ζ; simp [weighted,inNoise,hx _ hy]

omit ha h H he hp hw hs hx [NeZero P.L] in
lemma gain_formula (A : D.Dynamics P ε) (a : ℕ) (φ ζ : Sm) :
    Complex.exp (smearSource j (blend P.L 1 (scalingDimension ε) (φ,ζ)) : ℂ) =
      (Complex.exp (smearSource (nextSource P.L (scalingDimension ε) j) φ : ℂ) * gain a A j) *
      normalized (lawAt A a) j ζ := by
  rw [smear_blend P.odd.pos _ hj,Complex.ofReal_add,Complex.exp_add,gain,normalized,
    mul_assoc,← Complex.exp_add _ (_ - _),add_sub_cancel]

theorem int₁ :
    Integrable (shellEval A φ (density₁ (a*P.L) A g m n j w)) (lawAt A a) := by
  let s := actual a A g m n φ
  let K := noiseK a A g m n φ
  let k := weighted A a j φ w
  let B := Complex.exp (smearSource (nextSource P.L (scalingDimension ε) j) φ : ℂ) * gain a A j
  have hl := lawAt_spec A a
  have h₀ := (torusK_admissible ha h n H he hl hp).integral (by omega) (by exact_mod_cast P.L1) hl
  have h₁ := ((marked_product ha h n H he hw hj hs).admissible ha h n H
    (sourceCost_moments A a hj) hp).integral (by omega) (by exact_mod_cast P.L1) hl
  have hm : Integrable (Marked s.fine K k) (lawAt A a) := by
    have hh : Integrable (Z s.fine (K+k) - Z s.fine K) (lawAt A a) := h₁.sub h₀
    rw [Z,gas_add adj_refl (fun _ _ => adj_symm) _ _ _ (weight_at A φ j hx),
      Z,add_sub_cancel_left] at hh
    exact hh
  have hu : shellEval A φ (density₁ (a*P.L) A g m n j w) = fun ζ => B * Marked s.fine K k ζ := by
    funext ζ
    unfold k B weighted
    rw [marked_mul,Pi.mul_apply,mark_eval,shellEval,density₁,gain_formula hj, mul_assoc _ (normalized _ _ _)]
    unfold s blend; rw [fine_eq,pow_one]; rfl
  rw [hu]; exact hm.const_mul _

include hw' hy

theorem int₂ :
    Integrable (shellEval A φ (density₂ (a*P.L) A g m n j w w')) (lawAt A a) := by
  let s := actual a A g m n φ
  let K := noiseK a A g m n φ
  let k := weighted A a j φ w
  let l := inNoise (L := P.L) ε φ w'
  let B := Complex.exp (smearSource (nextSource P.L (scalingDimension ε) j) φ : ℂ) * gain a A j
  have hl : At y l := by intro Y hY; funext ζ; simp [l,inNoise,hy _ hY]
  have hi : ∀ k, s.Admissible (lawAt A a) k → Integrable (Z s.fine k) (lawAt A a) :=
    fun _ h => h.integral (by omega) (by exact_mod_cast P.L1) (lawAt_spec A a)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := four_admissible ha h n H he hw hw' hj hs hp
  have hm : Integrable (Pair s.fine K k l) (lawAt A a) := by
    rw [pair_eq _ _ (weight_at A φ j hx) hl]
    exact (((hi _ h₃).sub (hi _ h₁)).sub (hi _ h₂)).add (hi _ h₀)
  have hu : shellEval A φ (density₂ (a*P.L) A g m n j w w') = fun ζ => B * Pair s.fine K k l ζ := by
    funext ζ
    unfold k B weighted
    rw [pair_mul,Pi.mul_apply,pair_eval,shellEval,density₂,gain_formula hj,mul_assoc _ (normalized _ _ _)]
    unfold s blend; rw [fine_eq,pow_one]; rfl
  rw [hu]; exact hm.const_mul _

end
end ConformalPhi4.Volume
