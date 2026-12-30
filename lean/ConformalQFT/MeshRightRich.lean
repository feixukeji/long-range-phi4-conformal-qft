import ConformalQFT.MeshBorn

/-! Finite moments of the mesh Boltzmann factor. Measurability in the
smooth fluctuation only needs the finitely many sample evaluations. -/

namespace ConformalQFT.Lattice.Mesh.Step

open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation
open scoped SchwartzMap Real

variable {K F : 𝓢(ℝ,ℝ)} {s : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5))
    {L σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

private lemma onsite_lower {g : ℂ} (hg : 0 < g.re) (m : ℂ) (c : ℝ) :
    ∃ a : ℝ, ∀ t, a ≤ (onsite g m c t).re := by
  let b := m.re - 6*g.re*c
  refine ⟨3*g.re*c^2 - m.re*c - b^2/(4*g.re), fun t => ?_⟩
  simp only [onsite, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, wick4, wick2]
  rw [sub_le_comm, le_div_iff₀ (by positivity : 0 < 4*g.re)]
  have h := sq_nonneg (2*g.re*t^2 + b)
  unfold b at *
  linarith only [h]

private lemma shifted_measurable {H : ℕ} (hH : Odd H) (g m : ℂ) (c : ℝ)
    (φ : BMS.Field σ hσ X) :
    Measurable (fun ζ => meshPotential H ∅ g m c (restrictSmooth σ hσ X ζ + φ)) := by
  have ht : Continuous (onsite g m c) := by
    unfold onsite wick4 wick2
    fun_prop
  unfold meshPotential
  refine Finset.measurable_fun_sum _ fun x _ =>
    (Finset.measurable_fun_sum _ fun z hz => ?_).div_const _
  have h := (Finset.mem_sdiff.mp hz).1
  simp only [sampleValue_add hH _ _ x h, sampleValue_smooth hH _ x h]
  exact ht.measurable.comp ((ev_meas_at _).add_const _)

/-- Positivity of the real part of the quartic coupling bounds the
exponential uniformly in the sampled values, without the cardinal interpolation identity. -/
theorem rich_exp (ho : Odd L) (k : ℕ) (g m : ℂ) (hg : 0 < g.re) (c : ℝ)
    (φ : BMS.Field σ hσ X) :
    let P := noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    Rich P (fun ζ => Complex.exp (-meshPotential (L^k) ∅ g m c (restrictSmooth σ hσ X ζ + φ))) := by
  intro P
  obtain ⟨a, ha⟩ := onsite_lower hg m c
  let H := L^k
  let A := ∑ x : X, (∑ _z ∈ sampleSet H ∅ x.val, a) / (H:ℝ)^3
  refine (Rich.const (μ := P) (Real.exp (-A))).mono
    (Complex.continuous_exp.measurable.comp
      (shifted_measurable (show Odd H from ho.pow) g m c φ).neg).aestronglyMeasurable ?_
  intro ζ
  rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.neg_re,
    Real.exp_le_exp, neg_le_neg_iff, meshPotential, Complex.re_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.re_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => ha _) (by positivity)

end ConformalQFT.Lattice.Mesh.Step
