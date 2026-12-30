import ConformalPhi4.Volume.FrontTilt

/-! Split the full integration at n, reduce the fine-band integral
at almost every coarse field, then use the remaining shell law. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm} [NeZero P.L] {l : ℕ} {μ ν : Measure Sm}

omit [NeZero P.L] in
lemma sideAt_real (L q i : ℕ) : (sideAt L q i : ℝ) = DCutoff.side L i q := by
  rw [sideAt_eq,period_real]

omit [NeZero P.L] in
lemma sideAt_fine {L : ℕ} (hL : 1 ≤ L) (q n l : ℕ) :
    (sideAt L (sideAt L q l - 3) n : ℝ) = DCutoff.side L (n+l) q := by
  rw [sideAt_real,sideAt_eq]; exact index_side hL n l q

omit [NeZero P.L] in
lemma dimension_low (A : D.Dynamics P ε) : 1 ≤ 2*scalingDimension ε := by
  unfold scalingDimension; linarith [A.S.small.range.2]

theorem two_band (A : D.Dynamics P ε)
    (hg : D.Gaussian (scalingDimension ε) P.L (n+l) q γ)
    (hμ : D.Gaussian (scalingDimension ε) P.L l q μ)
    (hν : D.Gaussian (scalingDimension ε) P.L n (sideAt P.L q l - 3) ν)
    {F G : Cylinder} {c : ℂ} (hc : c ≠ 0)
    (hi : Integrable (F (sideAt P.L (sideAt P.L q l - 3) n)) γ)
    (he : ∀ φ ∈ periodicSet (sideAt P.L q l),
      Integrable (fun ζ => F (sideAt P.L (sideAt P.L q l - 3) n) (shrink A n φ + ζ)) ν →
      (∫ ζ, F (sideAt P.L (sideAt P.L q l - 3) n) (shrink A n φ + ζ) ∂ν) =
        c * G (sideAt P.L q l) φ) :
    (∫ ψ, F (sideAt P.L (sideAt P.L q l - 3) n) ψ ∂γ) = c * run A q l (G (sideAt P.L q l)) := by
  have := hμ.1
  have := hν.1
  have hv : D.Gaussian (scalingDimension ε) P.L n (index P.L l q) ν := by
    rwa [sideAt_eq] at hν
  have hd := dimension_low A
  rw [integral_split P.odd.pos hd hg hμ hv hi]
  rw [gaussian_split P.odd.pos hd hg hμ hv] at hi
  have h₂ := hi.comp_measurable (blend_measurable P.L n (scalingDimension ε))
  let a := sideAt P.L q l
  let b := sideAt P.L (a-3) n
  have ha : (fun φ => ∫ ζ, F b (shrink A n φ + ζ) ∂ν) =ᵐ[μ] (fun φ => c * G a φ) := by
    filter_upwards [hμ.2.2.2.2,h₂.prod_right_ae] with φ hp hi'
    rw [← sideAt_real] at hp
    exact he _ hp hi'
  have hu := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) (G a)).mp
    (h₂.integral_prod_left.congr ha)
  exact (integral_congr_ae ha).trans ((integral_const_mul _ _).trans
    (congrArg (c * ·) (integrate_all P.odd.pos hd (shells_spec A q) _ hμ hu)))

end
end ConformalPhi4.Volume
