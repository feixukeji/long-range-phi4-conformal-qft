import ConformalQFT.RadialGapCompression

/-! The diagonal matrix coefficient of a smeared vector, including the
amplitude of the continuum field on both sides of the sphere. -/
namespace ConformalQFT.Radial
open MeasureTheory Filter Topology Set ConformalPhi4
open Flow.FC
open scoped InnerProductSpace
open Mark (Channel)
noncomputable section
set_option maxHeartbeats 2200000
variable {n m : ℕ} {u : Fin n → Test} {v : Fin m → Test}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Δ t : ℝ} {ν : Law} {S : Moments} {V : Tuple → H} {D : ℝ → H →L[ℂ] H}
    {R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H} {F : H ≃ₗᵢ[ℂ] H}

lemma empty_wave (V : Tuple → H) : wave V (fun i : Fin 0 => Fin.elim0 i) = V empty := by
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  have : IsProbabilityMeasure (volume : Measure (Fin 0 → R3)) :=
    ⟨Measure.pi_empty_univ (fun _ => (volume : Measure R3))⟩
  have he : weighted V (fun i : Fin 0 => Fin.elim0 i) = fun _ => V empty := by
    funext x
    have hx : x = empty.x := Subsingleton.elim (α := Fin 0 → R3) _ _
    rw [weighted,weight,Finset.univ_eq_empty,Finset.prod_empty,Complex.ofReal_one,one_smul,hx]
    exact point_at V (show empty.x ∈ interiorList 0 from ⟨empty.distinct,empty.inside⟩)
  rw [wave,he]
  simp

lemma test_pair_int (hs : HasPointwiseCorrelations ν S) (u : Fin n → Test) (v : Fin m → Test) :
    Integrable (fun φ => poly u φ * poly v φ) ν :=
  (hs.integrable_moment _ (Fin.append u v)).congr (ae_of_all _ (poly_append u v))

lemma poly_amp (a : ℝ) (u : Fin n → Test) (φ : Config) :
    poly u (a • φ) = a^n * poly u φ := by
  simp only [poly,UV.amplitude_ev,map_smul,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma signed_amp (a : ℝ) (c : Channel) (ν : Law) (u : Fin n → Test) (φ : Config) :
    signed c (UV.amplify a ν) u (a • φ) = a^n * signed c ν u φ := by
  have h : (∫ ψ, poly u ψ ∂UV.amplify a ν) = a^n * ∫ ψ, poly u ψ ∂ν := by
    rw [UV.amplify,integral_map (UV.amplitude_meas _).aemeasurable
      (continuous_poly u).aestronglyMeasurable]
    simp_rw [poly_amp,integral_const_mul]
  cases c <;> simp only [signed,Pi.sub_apply,h,poly_amp,mul_sub]

lemma signed_integral_amp (a : ℝ) (c : Channel) (ν : Law) (u : Fin n → Test) (v : Fin m → Test) :
    (∫ ψ, signed c (UV.amplify a ν) u ψ * poly v ψ ∂UV.amplify a ν) =
      a^(n+m) * ∫ ψ, signed c ν u ψ * poly v ψ ∂ν := by
  have hm : Continuous (fun ψ => signed c (UV.amplify a ν) u ψ * poly v ψ) :=
    (signed_continuous ..).mul (continuous_poly _)
  nth_rw 1 [UV.amplify]
  rw [integral_map (UV.amplitude_meas _).aemeasurable hm.aestronglyMeasurable,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ψ => by
    simp only [signed_amp,poly_amp,pow_add]; ring)

namespace Realizes
variable (h : Realizes Δ S V D R F)
include h

lemma exterior_vacuum (hs : HasPointwiseCorrelations ν S) (hu : Nice u) :
    ⟪wave V u,V empty⟫_ℂ = (↑(∫ φ, poly (exteriorTests Δ hu) φ ∂ν) : ℂ) := by
  have he : Nice (fun i : Fin 0 => (Fin.elim0 i : Test)) :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ _ =>
      ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  have hh := h.pair_wave hs hu he
  rw [empty_wave] at hh
  simpa only [poly,Finset.univ_eq_empty,Finset.prod_empty,one_mul] using hh

lemma project_wave (hs : HasPointwiseCorrelations ν S) (hu : Nice u) (hv : Nice v)
    (c : Channel) :
    ⟪wave V u,project c (V empty) R (wave V v)⟫_ℂ =
      (↑(∫ φ, signed c ν v φ * poly (exteriorTests Δ hu) φ ∂ν) : ℂ) := by
  let w := exteriorTests Δ hu
  cases c with
  | scalar =>
    rw [project,inner_sub_right,inner_smul_right,h.vacuum_wave hs hv,h.exterior_vacuum hs hu,
      h.pair_wave hs hu hv]
    simp only [signed,sub_mul]
    have hi : Integrable (poly w) ν := hs.integrable_moment _ w
    erw [integral_sub (test_pair_int hs v w) (hi.const_mul (∫ φ, poly v φ ∂ν)),
      integral_const_mul,Complex.ofReal_sub,Complex.ofReal_mul]
  | spin j hj =>
    have h₀ := test_pair_int hs v w
    have h₁ := test_pair_int hs (mirrorTests 0 v) w
    have h₂ := test_pair_int hs (mirrorTests j v) w
    have h₃ := test_pair_int hs (mirrorTests 0 (mirrorTests j v)) w
    rw [project,← h.wave_reflect hs hv j,← h.wave_reflect hs hv 0,
      ← h.wave_reflect hs (hv.reflect j) 0,inner_sub_right,inner_sub_right,inner_sub_right,
      h.pair_wave hs hu hv,h.pair_wave hs hu (hv.reflect 0),h.pair_wave hs hu (hv.reflect j),
      h.pair_wave hs hu ((hv.reflect j).reflect 0)]
    simp only [signed,Pi.sub_apply,sub_mul]
    erw [integral_sub (h₀.sub h₁) (h₂.sub h₃),integral_sub' h₀ h₁,integral_sub' h₂ h₃]
    simp only [Complex.ofReal_sub,w]

theorem wave_diagonal {a : ℝ} [IsProbabilityMeasure (UV.amplify a ν)]
    (hs : HasPointwiseCorrelations (UV.amplify a ν) S) (hu : Nice u)
    (c : Channel) (ht : 0 ≤ t) :
    let z := project c (V empty) R (wave V u)
    ‖⟪z,D t z⟫_ℂ‖ =
      mult c * (|a^(n+n)| *
        |∫ φ, signed c ν (scaledTests Δ t u) φ * poly (exteriorTests Δ hu) φ ∂ν|) := by
  dsimp only
  rw [h.project_time _ ht,h.project_pair hs,← h.wave_scaled hs hu ht,
    h.project_wave hs hu (hu.scaled Δ ht),signed_integral_amp,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (mult_pos _).le,Real.norm_eq_abs,abs_mul]

end Realizes

namespace Mark
open Flow BMS Volume DCutoff
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {Q : DCutoff}
    {ε g m₀ C B : ℝ} {A : Q.Dynamics P ε} {U : PairPlan P}
    {G : Dynamics.Frame A g m₀ C B} {δ K a : ℝ}

theorem fast_wave (d : Limit.PointCase G U ν) (p : Point.Paths G K)
    [IsProbabilityMeasure (UV.amplify a ν)] (hs : HasPointwiseCorrelations (UV.amplify a ν) S)
    (h : Realizes (scalingDimension ε) S V D R F) (hδ : 0 < δ)
    (hn : 0 < n) (hu : Nice u) (hw : Window δ u) (c : Channel) (hc : c.allowed n)
    (hγ : 0 < c.exponent (scalingDimension ε)) :
    project c (V empty) R (wave V u) ∈ h.fast hγ := by
  have ht := Real.log_pos P.L1
  refine h.fast_shift hγ ht _ fun β hβ => ?_
  obtain ⟨J,hJ,hb⟩ := polynomial_decay d p hδ hn hw c hc
    (exterior_compact (scalingDimension ε) hu) hβ
  have hm := mult_pos c
  refine ⟨mult c * (|a^(n+n)| * J),by positivity,fun k => ?_⟩
  rw [h.wave_diagonal hs hu c (by positivity),mul_assoc (mult c) _ (Real.exp _),
    mul_assoc |a^(n+n)|]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)) hm.le

end Mark
end
end ConformalQFT.Radial
