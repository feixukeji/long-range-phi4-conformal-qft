import ConformalQFT.TwistEndTrace
import ConformalQFT.TwistEndBounds

/-! §4.6. Terminal estimates for the signed, interpolated lattice field.
`exponential_trace` is uniform in the odd mesh size for each fixed odd
side. `source_bound` controls evaluations on all translates. The threshold
for the partition function is chosen before the size of the source. -/
namespace ConformalQFT.Lattice.Mesh.End
open MeasureTheory Set ConformalPhi4 Flow Flow.FC Tiling BMS Classical
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

private lemma integrate {P : Measure Sm} {f : Sm → ℂ} {R : Sm → ℝ} {B C b : ℝ}
    (hi : Integrable R P) (hB : (∫ φ, R φ ∂P) ≤ B) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hm : Measurable f) (hf : ∀ᵐ φ ∂P, ‖f φ‖ ≤ C*b*R φ) :
    Integrable f P ∧ ‖∫ φ, f φ ∂P‖ ≤ C*B*b := by
  have hu := hi.const_mul (C*b)
  refine ⟨hu.mono' hm.aestronglyMeasurable hf,(norm_integral_le_of_norm_le hu hf).trans ?_⟩
  rw [integral_const_mul,mul_right_comm C B]
  exact mul_le_mul_of_nonneg_left hB (mul_nonneg hc hb)

theorem terminal {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (F : 𝓢(ℝ,ℝ)) {q : ℕ} [NeZero q] (hq : Odd q) :
    ∃ κ₀ > (0:ℝ), ∃ B > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ A ≥ (1:ℝ), ∃ δ > (0:ℝ),
      ∀ M ≥ (0:ℝ), ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ {H : ℕ} (hH : Odd H),
      let P := law hs F s hq hH
      let R := fun φ => Real.exp (10*κ*‖restrictSmooth 6 (by decide) (blocks q) φ‖^2)
      Integrable R P ∧ (∫ φ, R φ ∂P) ≤ B ∧
      ∀ g ∈ Ioc 0 δ, ∀ m c : ℝ, |m| ≤ g → |c| ≤ A →
      ∀ U : Volume.Activities q, size κ δ U →
      let Z := read H g m c U
      Integrable Z P ∧ 1/2 ≤ (∫ φ, Z φ ∂P).re ∧
      ∀ b ≥ (0:ℝ), ∀ W : Volume.Activities q, size κ b W → ∀ j : Sm → ℝ, Measurable j →
      ∀ t ∈ Icc 0 M,
        (∀ φ, twistedField q φ → |j φ| ≤ t * ‖restrictSmooth 6 (by decide) (blocks q) φ‖) →
      let K' := insertion H g m c U W
      Integrable (fun φ => (Real.exp (j φ):ℂ)*K' φ) P ∧
      Integrable (fun φ => (↑(Real.exp (j φ)-1):ℂ)*Z φ) P ∧
      ‖∫ φ, (Real.exp (j φ):ℂ)*K' φ ∂P‖ ≤ C*b ∧
      ‖∫ φ, (↑(Real.exp (j φ)-1):ℂ)*Z φ ∂P‖ ≤ C*t := by
  obtain ⟨κ₀,h₀,htrace⟩ := exponential_trace hs hr F hq
  refine ⟨κ₀,h₀,Real.exp 1,Real.exp_pos _,fun κ hκ A hA => ?_⟩
  obtain ⟨L,hL,hlow⟩ := read_lower q hκ.1 hA
  let δ := min 1 ((1/2)/(L*Real.exp 1))
  have hd : δ ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (by positivity),min_le_left ..⟩
  have hsmall : δ * (L*Real.exp 1) ≤ 1/2 :=
    (le_div_iff₀ (by positivity : 0 < L*Real.exp 1)).mp (min_le_right ..)
  refine ⟨δ,hd.1,fun M _ => ?_⟩
  have hC := readCost_pos q A κ M
  refine ⟨readCost q A κ M * Real.exp 1,by positivity,?_⟩
  intro s he H hH P R
  obtain ⟨hi,hB⟩ := htrace κ hκ s he hH
  change Integrable R P at hi
  change (∫ φ, R φ ∂P) ≤ Real.exp 1 at hB
  have ht : ∀ᵐ φ ∂P, twistedField q φ := law_twisted hs F s hq hH
  refine ⟨hi,hB,?_⟩
  intro g hg m c hm hc U hu Z
  have hg' := hg.2.trans hd.2
  have hz : Measurable Z := read_meas hH g m c hu
  have hZ : Integrable Z P := (hi.const_mul (gasCost q A)).mono' hz.aestronglyMeasurable
    (ht.mono fun φ hφ => (read_le hH hA hg.1 hg' hm hc hκ.1 hd hu hφ).trans
      (mul_le_mul_of_nonneg_left (guard_le hκ.1 q φ) (gasCost_pos ..).le))
  refine ⟨hZ,?_,?_⟩
  · have h₁ := integrable_const (μ := P) (1:ℝ)
    have h₂ := hi.const_mul (δ*L)
    have h := integral_mono_ae (h₁.sub h₂) hZ.re
      (ht.mono fun φ hφ => hlow δ hd hH g hg m c hm hc U hu φ hφ)
    rw [integral_re hZ,integral_sub' h₁ h₂,integral_const,probReal_univ,one_smul,
      integral_const_mul] at h
    have hh := mul_le_mul_of_nonneg_left hB (mul_nonneg hd.1.le hL.le)
    exact le_trans (by linarith only [hsmall,hh]) h
  intro b hb W hw j hj t htm hjt K'
  have hpair := ht.mono fun φ hφ =>
    with_source hH hA hg.1 hg' hm hc hκ.1 hd hu hb hw hφ htm (hjt φ hφ)
  have hmark := integrate (f := fun φ => (Real.exp (j φ):ℂ)*K' φ) hi hB hC.le hb
    ((Complex.continuous_ofReal.measurable.comp hj.exp).mul (insertion_meas hH g m c hu hw))
    (hpair.mono fun _ h => h.1)
  have hdiff := integrate (f := fun φ => (↑(Real.exp (j φ)-1):ℂ)*Z φ) hi hB hC.le htm.1
    ((Complex.continuous_ofReal.measurable.comp (hj.exp.sub_const 1)).mul hz)
    (hpair.mono fun _ h => h.2)
  exact ⟨hmark.1,hdiff.1,hmark.2,hdiff.2⟩

end
end ConformalQFT.Lattice.Mesh.End
