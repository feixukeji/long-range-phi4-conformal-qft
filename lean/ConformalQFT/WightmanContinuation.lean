import ConformalQFT.WightmanRational

/-! Scalar conformal change of variables by one-variable continuation.
The positions and the acting matrix are continued on the same line.
At its real points both belong to the Euclidean real form. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1300000
variable {A : Motion} {n : ℕ} {z : Points n} {t : ℂ}

def safe (A : Motion) (z : Points n) := {t : ℂ |
  bil (pathAxis A t) (pathAxis A t) ≠ 0 ∧ 0 < (denom (pathMap A t) 0).re ∧
    lineTo z t ∈ tube n ∧ valid (pathMap A t) (lineTo z t) ∧
      mapped (pathMap A t) (lineTo z t) ∈ tube n}

lemma regular_safe (h : t ∈ safe A z) : RegularAt (pathMap A) t := fun _ hu =>
  path_analytic hu h.1

lemma safe_open (A : Motion) (z : Points n) : IsOpen (safe A z) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have h := regular_safe ht
  have ha := axis_analytic A t
  have hl := line_analytic z t
  have hp : ∀ᶠ s in 𝓝 t, valid (pathMap A s) (lineTo z s) :=
    eventually_all.mpr fun i =>
      (Complex.continuous_re.continuousAt.comp
        (h.denom (analyticAt_pi_iff.mp hl i)).continuousAt).eventually
          (lt_mem_nhds (ht.2.2.2.1 i))
  exact ((bil_analytic ha ha).continuousAt.eventually_ne ht.1).and
    (((Complex.continuous_re.continuousAt.comp
      (h.denom (analyticAt_const (v := (0:TubePoint)))).continuousAt).eventually
        (lt_mem_nhds ht.2.1)).and ((hl.continuousAt.eventually
          ((tube_open n).mem_nhds ht.2.2.1)).and (hp.and
            ((h.mapped hl ht.2.2.2.1).continuousAt.eventually ((tube_open n).mem_nhds ht.2.2.2.2)))))

lemma line_tube (hz : z ∈ tube n) (ht : t ∈ spine) : lineTo z t ∈ tube n := by
  intro i j hij
  have h := tilt_upper ht (w := z j-z i) (hz i j hij)
  rw [tilt_sub] at h
  exact h

lemma path_end (h : bil (normal A) (normal A) ≠ 0) :
    pathMap A Complex.I = extend A := by
  rw [pathMap,neg_mul,Complex.I_mul_I,neg_neg,deform_end h]

lemma path_real (A : Motion) (s : ℝ) :
    pathMap A s = deform A (height (-s)) := by
  rw [pathMap,height,Complex.ofReal_neg,neg_mul,neg_mul,mul_comm]

variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1) (hg : GloballyConformal Δ S)
include hi hc hv he hd hg

lemma real_change (hA : bil (normal A) (normal A) ≠ 0) {s : ℝ} (hs : (s:ℂ) ∈ safe A z)
    (hc' : ∀ i, back (z i) + s • companion (z i) ≠ 0) :
    scalar V (lineTo z s) =
      multiplier Δ (pathMap A s) (lineTo z s) *
        scalar V (mapped (pathMap A s) (lineTo z s)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  rw [line_real] at h₃ h₄ h₅ ⊢
  refine wick_form hi hc hv he hd hg (deform_orthogonal hA h₁) ?_ h₂
    (ordered_tube.mp h₃) hc' h₄ h₅
  rw [path_real]
  exact deform_tau hA _

lemma scalar_change (hA : bil (normal A) (normal A) ≠ 0)
    (hs : spine ⊆ safe A z) (hn : ∀ i, (z i 0).im ≠ 0) :
    scalar V z = multiplier Δ (extend A) z * scalar V (mapped (extend A) z) := by
  obtain ⟨D,ho,hc',hD,h₀,h₁⟩ := line_domain (safe_open A z) hs
  let F (s) := scalar V (lineTo z s)
  let G (s) := multiplier Δ (pathMap A s) (lineTo z s) *
    scalar V (mapped (pathMap A s) (lineTo z s))
  have hF : AnalyticOnNhd ℂ F D := fun s h =>
    (scalar_analytic hi hc hv he hd n _ (hD h).2.2.1).comp (line_analytic z s)
  have hG : AnalyticOnNhd ℂ G D := by
    intro s h
    have hu := hD h
    have ha := regular_safe hu
    have hl := line_analytic z s
    exact (ha.multiplier hl hu.2.2.2.1 Δ).mul ((scalar_analytic hi hc hv he hd n _ hu.2.2.2.2).comp
      (f := fun s => mapped (pathMap A s) (lineTo z s)) (ha.mapped hl hu.2.2.2.1))
  have hEq : EqOn F G D := by
    refine identity_real hc' h₀ hF hG ?_
    have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have hn' : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, back (z i)+s • companion (z i) ≠ 0 := by
      refine eventually_all.mpr fun i => ?_
      have hb : back (z i) ≠ 0 := fun h => hn i (congrArg (fun a : R3 => a 0) h)
      exact (show Continuous (fun s : ℝ => back (z i)+s • companion (z i)) by fun_prop).continuousAt
        |>.eventually_ne (by simpa)
    filter_upwards [ht.eventually (ho.mem_nhds h₀),eventually_nhdsWithin_of_eventually_nhds hn']
      with s h h'
    rw [zero_add]
    exact real_change hi hc hv he hd hg hA (hD h) h'
  simpa only [F,G,line_end,path_end hA] using hEq h₁

end
end ConformalQFT.Spacetime.Projective
