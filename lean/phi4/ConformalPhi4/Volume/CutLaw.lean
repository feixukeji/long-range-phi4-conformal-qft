import ConformalPhi4.Volume.Moment

/-! Identification of the actual finite cutoff Laplace transform with the
ratio of the two iterated bare integrals. No volume limit is taken here. -/
open MeasureTheory Filter
open scoped SchwartzMap
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS.FluctuationLaw

variable {D : DCutoff} {Δ g m : ℝ} {L N k q M : ℕ} {γ : Measure Sm}
  {j : E3 → ℝ} {ν : Measure (Field R3)} {f : 𝓢(R3,ℝ)}

def bareSource (Λ Δ : ℝ) (f : 𝓢(R3,ℝ)) := nextSource Λ⁻¹ Δ (f ∘ DCutoff.euclid)

theorem bareSource_BC {Λ : ℝ} (h : 0 < Λ) (Δ : ℝ) (hf : HasCompactSupport f) :
    Ward1.BC (bareSource Λ Δ f) :=
  nextSource_BC (inv_pos.mpr h) Δ (Ward1.BC.ofCont (f.continuous.comp DCutoff.euclid.continuous)
    (hf.comp_homeomorph DCutoff.euclid.toHomeomorph))

theorem bareSource_smear {Λ : ℝ} (h : 0 < Λ) (Δ : ℝ) (f : 𝓢(R3,ℝ)) (φ : Sm) :
    smearSource (bareSource Λ Δ f) φ = ∫ x, Λ^Δ * DCutoff.eval φ (Λ • x) * f x := by
  rw [bareSource,← smear_coarse (inv_pos.mpr h),Real.inv_rpow h.le,
    Real.rpow_neg h.le,inv_inv,inv_inv,smearSource,← int_R3]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

def gibbs (D : DCutoff) (Δ g m a : ℝ) (j : E3 → ℝ) (φ : Sm) :=
  Real.exp (-D.V Δ g m a φ + smearSource j φ)

theorem gibbs_integrable (hL : 1 ≤ L) (hg : 0 < g) (law : D.Gaussian Δ L M q γ)
    (m a : ℝ) (hj : Ward1.BC j) : Integrable (gibbs D Δ g m a j) γ := by
  let c := D.P Δ 0 1 0
  let B := (|m| + 6*g*|c|)^2/(4*g) + 3*g*c^2 + |m| * |c|
  let C := Real.exp (-(∫ _ in DCutoff.cell a, -B))
  have hb (φ) : Real.exp (-D.V Δ g m a φ) ≤ C := by
    unfold C
    rw [Real.exp_le_exp,neg_le_neg_iff]
    exact integral_mono (cell_integrable continuous_const a) (cell_integrable (density_cont _ _ c φ) a)
      (fun _ => CutMeas.pot_lo hg m c _)
  have hi := (smear_exp hL law hj).1
  unfold gibbs
  simp only [Real.exp_add]
  exact hi.bdd_mul ((D.measurable_V Δ g m a).neg.exp.aestronglyMeasurable)
    (ae_of_all _ fun φ => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hb φ)

/-- The law may be any witness of IsCut. The Gaussian on the right can be
chosen independently. Finiteness here is for each cutoff separately. -/
theorem cut_laplace (hL : 1 ≤ L) (hg : 0 < g) (h : D.IsCut Δ g m L N k q ν)
    (law : D.Gaussian Δ L (N+k) q γ) (hf : HasCompactSupport f) :
    let a := DCutoff.side L (N+k) q
    let j := bareSource ((L:ℝ)^N) Δ f
    Integrable (fun φ => Real.exp (φ f)) ν ∧
      (∫ φ, Real.exp (φ f) ∂ν) = (∫ φ, gibbs D Δ g m a j φ ∂γ) /
        ∫ φ, Real.exp (-D.V Δ g m a φ) ∂γ := by
  intro a j
  obtain ⟨μ,T,hμ,hm,hT,hi,_,rfl⟩ := h
  have he := hμ.unique law
  subst μ
  have ht := pow_pos (show (0:ℝ) < L by exact_mod_cast hL) N
  let U := fun ζ => -D.V Δ g m a ζ
  have hp : Measurable (fun φ : Field R3 => Real.exp (φ f)) :=
    (WeakDual.eval_continuous f).measurable.exp
  have ht' : (fun ζ => T ζ f) =ᵐ[γ.tilted U] smearSource j := by
    filter_upwards [(tilted_absolutelyContinuous γ U).ae_le hT] with ζ hζ
    exact (hζ f).trans (bareSource_smear ht Δ f ζ).symm
  have hsm := ht'.fun_comp Real.exp
  constructor
  · rw [integrable_map_measure hp.aestronglyMeasurable hm.aemeasurable]
    refine Integrable.congr ?_ hsm.symm
    rw [integrable_tilted_iff hi]
    have hgi := gibbs_integrable hL hg law m a (bareSource_BC ht Δ hf)
    unfold gibbs at hgi
    simpa only [smul_eq_mul,Function.comp_apply,Real.exp_add] using hgi
  · rw [integral_map hm.aemeasurable hp.aestronglyMeasurable]
    refine (integral_congr_ae hsm).trans ?_
    exact integral_exp_tilted U (smearSource j)

theorem cut_descend (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (h : D.IsCut Δ g m L N k q ν) (hf : HasCompactSupport f)
    {η : ℕ → Measure Sm} (hη : ∀ i, ShellLaw D Δ (period L i q) L (η i)) :
    let a := DCutoff.side L (N+k) q
    let j := bareSource ((L:ℝ)^N) Δ f
    (∫ φ, Real.exp (φ f) ∂ν) =
      descend L Δ η (N+k) (gibbs D Δ g m a j) /
        descend L Δ η (N+k) (fun ζ => Real.exp (-D.V Δ g m a ζ)) := by
  intro a j
  obtain ⟨γ,law⟩ := D.exists_gaussian Δ hL (N+k) q
  have hj := bareSource_BC (pow_pos (show (0:ℝ) < L by exact_mod_cast hL) N) Δ hf
  rw [(cut_laplace hL hg h law hf).2,
    integrate_all hL hd hη _ law (gibbs_integrable hL hg law m a hj),
    partition hL hd hη law hg m]

theorem exists_shells (D : DCutoff) (hL : 1 ≤ L) (Δ : ℝ) (q : ℕ) :
    ∃ η : ℕ → Measure Sm, ∀ i, ShellLaw D Δ (period L i q) L (η i) := by
  choose η hη using fun i => D.exists_gaussian Δ hL 1 (index L i q)
  exact ⟨η,hη⟩

end
end ConformalPhi4.Volume
