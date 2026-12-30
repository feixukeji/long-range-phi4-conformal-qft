import ConformalQFT.TwistedIntegration

/-! Disintegration at the observation scale. Only the original lattice
values of the field remaining after the prefix occur in the integral. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Classical Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
set_option Elab.async false

variable {N a L : ℕ} {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (S : System) {g m : ℝ}

def prefixLaw (S : System) (N k : ℕ) (φ : Sm) :=
  assemble S.F (power S.ε) S.L N k (Measure.dirac (sample N S.L k S.ε φ))

lemma assemble_prob (F : ℝ → ℝ) (s l : ℝ) (N k : ℕ) (μ : Measure (Vector N))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (assemble F s l N k μ) := by
  induction k generalizing μ with
  | zero => exact inferInstanceAs (IsProbabilityMeasure μ)
  | succ k ih => rw [assemble]; exact ih _

instance prefix_probability (N k : ℕ) (φ : Sm) : IsProbabilityMeasure (prefixLaw S N k φ) :=
  assemble_prob ..

lemma assemble_convolution (F : ℝ → ℝ) (s l : ℝ) (N k : ℕ) (μ ν : Measure (Vector N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    assemble F s l N k (μ ∗ ν) = assemble F s l N k μ ∗ ν := by
  induction k generalizing μ with
  | zero => rfl
  | succ k ih =>
    simp only [assemble]
    rw [← Measure.conv_assoc,ih]

lemma split_law (k : ℕ) (μ : Measure (Vector N)) [IsProbabilityMeasure μ] :
    assemble S.F (power S.ε) S.L N k μ =
      assemble S.F (power S.ε) S.L N k (Measure.dirac 0) ∗ μ := by
  rw [← assemble_convolution,Measure.dirac_zero_conv]

lemma disintegrate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → Vector N} (hf : Measurable f) (k : ℕ) {G : Vector N → ℝ}
    (hm : Measurable G) (hi : Integrable G (assemble S.F (power S.ε) S.L N k (μ.map f))) :
    let H := fun ω => ∫ x, G x ∂assemble S.F (power S.ε) S.L N k (Measure.dirac (f ω))
    Integrable H μ ∧ (∫ x, G x ∂assemble S.F (power S.ε) S.L N k (μ.map f)) = ∫ ω, H ω ∂μ := by
  intro H
  let ν := assemble S.F (power S.ε) S.L N k (Measure.dirac 0)
  have := assemble_prob S.F (power S.ε) S.L N k (Measure.dirac 0)
  have := Measure.isProbabilityMeasure_map (μ := μ) hf.aemeasurable
  have he : assemble S.F (power S.ε) S.L N k (μ.map f) =
      (ν.prod μ).map (fun z => z.1 + f z.2) := by
    rw [split_law S,Measure.conv]
    have ht := Measure.map_prod_map ν μ measurable_id hf
    rw [Measure.map_id] at ht
    rw [ht,Measure.map_map measurable_add (measurable_id.prodMap hf)]
    rfl
  have hh : H = fun ω => ∫ y, G (y + f ω) ∂ν := by
    funext ω
    unfold H
    rw [split_law S,Measure.conv_dirac,integral_map
      (show Measurable (fun y : Vector N => y + f ω) by fun_prop).aemeasurable
      hm.aestronglyMeasurable]
  rw [he] at hi ⊢
  have hx : Measurable (fun z : Vector N × Ω => z.1 + f z.2) :=
    measurable_fst.add (hf.comp measurable_snd)
  have hi' := hi.comp_measurable hx
  rw [hh,integral_map hx.aemeasurable hm.aestronglyMeasurable]
  exact ⟨hi'.integral_prod_right,integral_prod_symm _ hi'⟩

def weight (s g m : ℝ) (N : ℕ) (x : Vector N) := Real.exp (tilt s g m N x.ofLp)

lemma weight_meas (s g m : ℝ) (N : ℕ) : Measurable (weight s g m N) :=
  ((tilt_continuous s g m N).comp (PiLp.continuous_ofLp _ _)).rexp.measurable

lemma weight_int (s : ℝ) (hg : 0 < g) (m : ℝ) (μ : Measure (Vector N))
    [IsProbabilityMeasure μ] : Integrable (weight s g m N) μ := by
  obtain ⟨C,hC⟩ := tilt_bound s hg m N
  refine Integrable.of_bound (weight_meas ..).aestronglyMeasurable (Real.exp C)
    (ae_of_all _ fun x => ?_)
  rw [weight,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans (hC x.ofLp))

def early (S : System) (g m : ℝ) (N k : ℕ) (φ : Sm) :=
  ∫ x, weight (power S.ε) g m N x ∂prefixLaw S N k φ

lemma prefix_step (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (ha : Odd a) (k : ℕ) (φ : Sm) :
    let N := a*S.L^(k+1)
    let f := fun ζ => sample N S.L k S.ε (Volume.down S.L S.ε φ + ζ)
    prefixLaw S N (k+1) φ = assemble S.F (power S.ε) S.L N k ((shell hs S k ha).map f) := by
  intro N f
  have he : shell hs S k ha = shellAt hs S.F S.ε S.L (ha.mul (S.odd.pow (n := k+1))) k := by
    have h : boxSize a S.L k = N := by unfold N; rw [boxSize,pow_succ',mul_assoc]
    unfold shell boxNoise shellAt
    simp only [h]
    rfl
  have ht : f = (fun y => y + sample N S.L (k+1) S.ε φ) ∘ sample N S.L k S.ε :=
    funext fun ζ => sample_mix S.odd N k S.ε (ζ,φ)
  simp only [prefixLaw,assemble]
  rw [Measure.conv_dirac,Contour.dimension,he,ht,← Measure.map_map
    (show Measurable (fun y : Vector N => y + sample N S.L (k+1) S.ε φ) by fun_prop)
    (sample_meas ..)]
  unfold shellAt
  rw [sample_noise hs hc _ S.odd]

lemma early_step (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (hg : 0 < g) (m : ℝ) (ha : Odd a) (k : ℕ) (φ : Sm) :
    early S g m (a*S.L^(k+1)) (k+1) φ =
      ∫ ζ, early S g m (a*S.L*S.L^k) k (Volume.down S.L S.ε φ + ζ) ∂shell hs S k ha := by
  let N := a*S.L^(k+1)
  have he : a*S.L*S.L^k = N := by rw [mul_assoc,← pow_succ']
  let f := fun ζ => sample N S.L k S.ε (Volume.down S.L S.ε φ + ζ)
  have hf : Measurable f := (sample_meas ..).comp (measurable_const.add measurable_id)
  have hi := weight_int (power S.ε) hg m (prefixLaw S N (k+1) φ)
  rw [prefix_step hs S hc ha k φ] at hi
  rw [early,prefix_step hs S hc ha k φ,he]
  exact (disintegrate S (shell hs S k ha) hf k (weight_meas ..) hi).2

end
end ConformalQFT.Lattice.Mesh.Quotient
