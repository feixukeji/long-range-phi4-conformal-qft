import ConformalQFT.OSDefinitions
import ConformalQFT.Growth
import ConformalQFT.Euclidean
import ConformalQFT.Pairing
import ConformalQFT.Tempered
import ConformalPhi4.MainTheorem

/-! The continuum input and those Euclidean axioms that are independent
of reflection positivity. All statements refer to one choice of ν and S. -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace ConformalQFT
open ConformalPhi4 Flow.FC
noncomputable section
set_option maxHeartbeats 1400000

theorem continuum_exists : ∃ ν S e, Continuum ν S e := mainWithBounds

variable {ν : ℝ → Law} {S : ℝ → Moments} {ε e : ℝ}

theorem Continuum.shrink (h : Continuum ν S e) {b : ℝ} (hb : 0 < b) (hbe : b ≤ e) :
    Continuum ν S b := by
  refine ⟨hb,fun x hx => h.2.1 x ⟨hx.1,hx.2.trans hbe⟩,fun ρ => ?_⟩
  obtain ⟨a,ha,_,hw⟩ := h.2.2 ρ
  exact ⟨min a b,lt_min ha hb,min_le_right ..,fun x hx =>
    hw x ⟨hx.1,hx.2.trans (min_le_left ..)⟩⟩

lemma empty_value {μ : Law} [IsProbabilityMeasure μ] {R : Moments}
    (hs : HasPointwiseCorrelations μ R) (x : Fin 0 → R3) : R 0 x = 1 := by
  have h := hs.moment 0 (fun _ => (0:Test))
  have he : (fun z => R 0 z) = fun _ => R 0 x := funext fun _ =>
    congrArg (R 0) (Subsingleton.elim ..)
  simp only [Finset.univ_eq_empty,Finset.prod_empty,one_mul] at h
  rw [he] at h
  have : IsProbabilityMeasure (volume : Measure (Fin 0 → R3)) :=
    ⟨Measure.pi_empty_univ (fun _ => (volume : Measure R3))⟩
  simpa using h.symm

theorem Continuum.euclidean_data (h : Continuum ν S e) (hε : ε ∈ Ioc 0 e) :
    (∀ x, S ε 0 x = 1) ∧ TemperedMoments (S ε) ∧ Growth (ν ε) ∧
    E1 (S ε) ∧ E3 (S ε) ∧ NoPairing (S ε) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x y : R3, x ≠ y → S ε 2 ![x,y] = c * ‖x-y‖^(-2*dim ε) := by
  obtain ⟨hp,⟨hi,hn,hc,_⟩,_,_,he⟩ := h.2.1 ε hε
  exact ⟨empty_value hc,tempered_of_correlations hc,growth _ he,
    euclidean hi hc,symmetric hc,no_pairing hc he hn,two_point hi hc hn⟩

lemma sign_invariant {μ : Law} {D : DCutoff} {L : ℕ} {Δ : ℝ} (hL : 0 < L)
    (hr : UV.Reference D L Δ μ) : Point.Invariant μ Point.flipTest := by
  obtain ⟨_,_,_,g₁,g₂,m,hg,hg',hl⟩ := hr
  obtain ⟨g,hg''⟩ := exists_between hg'
  exact Point.even_law hL (hg.trans hg''.1) (hl g hg'')

lemma odd_vanish {μ : Law} {R : Moments} (hc : HasPointwiseCorrelations μ R)
    (hi : Point.Invariant μ Point.flipTest) {n : ℕ} (hn : Odd n)
    {x : Fin n → R3} (hx : x ∈ Conf (Fin n) R3) : R n x = 0 := by
  refine eq_of_prodTest (T₁ := R n) (T₂ := fun _ => 0) isOpen_conf
    (hc.cont n) continuousOn_const ?_ hx
  intro f hf
  simp only [mul_zero,integral_zero]
  exact (hc.moment n hf.schwartz).symm.trans (Point.odd_zero hi hn _)

/-- Preserve the reference realization, needed for local insertions.
The lower bound on the block length can be chosen before the neighborhood. -/
theorem reference_family :
    ∃ (D : DCutoff) (t : ℝ → ℝ) (σ : Mollifier R3) (M : BMS.NoiseBasis σ)
      (μ : ℝ → Law) (S : ℝ → Moments) (e : ℝ),
    UV.Shape D t ∧ UV.Common D M μ ∧ e ≤ 1/5 ∧
    Continuum (fun ε => UV.amplify (t ε) (μ ε)) S e ∧
    ∀ ε ∈ Ioc 0 e, Point.Invariant (UV.amplify (t ε) (μ ε)) Point.flipTest ∧
      ∀ (n : ℕ), Odd n → ∀ x ∈ Conf (Fin n) R3, S ε n x = 0 := by
  classical
  obtain ⟨D,t,σ,M,μ,hs,h,hw⟩ := theoremUVFamily
  obtain ⟨a,ha,hp⟩ := h.normalizedPoints hs
  obtain ⟨Q,_,U,hq⟩ := h 0
  obtain ⟨b,hb,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hq
  let R : ℝ → Moments := fun ε =>
    if hε : ε ∈ Ioc 0 a then (hp ε hε).choose else fun _ _ => 0
  have hc : Continuum (fun ε => UV.amplify (t ε) (μ ε)) R a := by
    refine ⟨ha,fun ε hε => ?_,fun ρ => ?_⟩
    · simp only [R,dif_pos hε]
      exact (hp ε hε).choose_spec
    obtain ⟨c,hc,hρ⟩ := hw ρ
    exact ⟨min a c,lt_min ha hc,min_le_left ..,fun ε hε =>
      hρ ε ⟨hε.1,hε.2.trans (min_le_right ..)⟩⟩
  let e := min (min a b) (1/5)
  have he : 0 < e := lt_min (lt_min ha hb) (by norm_num)
  have H := hc.shrink he ((min_le_left ..).trans (min_le_left ..))
  refine ⟨D,t,σ,M,μ,R,e,hs,h,min_le_right ..,H,fun ε hε => ?_⟩
  obtain ⟨_,_,_,ham⟩ := hs.amplitude
  obtain ⟨_,ht,_⟩ := ham ε ⟨hε.1,hε.2.trans (min_le_right ..)⟩
  have hsel := hu (show ε ∈ Ioc 0 b from
    ⟨hε.1,hε.2.trans ((min_le_left ..).trans (min_le_right ..))⟩)
  have hi := sign_invariant Q.odd.pos (hsel.reference.normalized Q.odd.pos ht)
  exact ⟨hi,fun _ hn _ hx => odd_vanish (H.2.1 ε hε).2.1.2.2.1 hi hn hx⟩

end
end ConformalQFT
