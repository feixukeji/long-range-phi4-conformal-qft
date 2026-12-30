import ConformalQFT.Wightman
import ConformalQFT.RadialGap
import ConformalQFT.LatticeReflection

/-! The Euclidean and Lorentzian conclusions for the same family
of correlation functions and the same lattice scaling limit. -/
namespace ConformalQFT
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC BMS

variable {D : DCutoff} {t : ℝ → ℝ} {σ : Mollifier R3} {M : NoiseBasis σ}
    {μ : ℝ → Law} {S : ℝ → Moments} {e : ℝ}

theorem reconstruction_of_reference (hs : UV.Shape D t) (hr : UV.Common D M μ)
    (he : e ≤ 1/5) (hc : Continuum (fun ε => UV.amplify (t ε) (μ ε)) S e)
    (hi : ∀ ε ∈ Ioc 0 e, Point.Invariant (UV.amplify (t ε) (μ ε)) Point.flipTest ∧
      ∀ (n : ℕ), Odd n → ∀ x ∈ Conf (Fin n) R3, S ε n x = 0)
    (hp : ReflectionStatement (fun ε => UV.amplify (t ε) (μ ε)) e) :
    ∃ b ∈ Ioc 0 e, ReconstructionStatement (fun ε => UV.amplify (t ε) (μ ε)) S b := by
  obtain ⟨b,hb,hg⟩ := Radial.spectrum_of_reference hs hr he hc hi
  refine ⟨b,hb,fun ε hε => ?_⟩
  have hε' : ε ∈ Ioc 0 e := ⟨hε.1,hε.2.trans hb.2⟩
  have hε'' : ε ∈ Ioc (0:ℝ) (1/5) := ⟨hε.1,hε'.2.trans he⟩
  have hd : dim ε ∈ Icc (7/10:ℝ) (3/4) := by
    unfold dim; constructor <;> linarith [hε''.1,hε''.2]
  obtain ⟨hm,⟨hv,hn,hcorr,_,hconf⟩,_,hnear,hex⟩ := hc.2.1 ε hε'
  have hpos := hp ε hε'
  have hgap := hg ε hε hpos
  have hos := os_of_spectrum (dim_range hε'') hv hcorr hnear hex hpos hgap
  have hw := Spacetime.reconstruct hd hv hcorr hconf hnear hex hpos hos hgap
  exact ⟨hos,Spacetime.analytic_of_reconstruction (euclidean hv hcorr) (symmetric hcorr) hw,
    hw,no_pairing hcorr hex hn,hgap,Stress.exclusion (by linarith [hd.1]) hv hcorr hn hgap⟩

theorem reference_continuum (hs : UV.Shape D t) (hr : UV.Common D M μ) :
    ∃ S e, e ≤ 1/5 ∧ Continuum (fun ε => UV.amplify (t ε) (μ ε)) S e ∧
      ∀ ε ∈ Ioc 0 e, Point.Invariant (UV.amplify (t ε) (μ ε)) Point.flipTest ∧
        ∀ n : ℕ, Odd n → ∀ x ∈ Conf (Fin n) R3, S ε n x = 0 := by
  classical
  have hw := hr.windows bmsEstimatesOrder9 bmsEstimatesOrder10 hs
    (LaplaceEstimates.sufficient (laplaceEstimates_of_BMS bmsEstimatesOrder9) hs)
  obtain ⟨a,ha,hp⟩ := hr.normalizedPoints hs
  obtain ⟨Q,_,U,hq⟩ := hr 0
  obtain ⟨b,hb,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hq
  let R : ℝ → Moments := fun ε =>
    if hε : ε ∈ Ioc 0 a then (hp ε hε).choose else fun _ _ => 0
  let e := min a (min b (1/5))
  have he : 0 < e := lt_min ha (lt_min hb (by norm_num))
  have H : Continuum (fun ε => UV.amplify (t ε) (μ ε)) R e := by
    refine ⟨he,fun ε hε => ?_,fun ρ => ?_⟩
    · have hε' : ε ∈ Ioc 0 a := ⟨hε.1,hε.2.trans (min_le_left ..)⟩
      simp only [R,dif_pos hε']
      exact (hp ε hε').choose_spec
    obtain ⟨c,hc,hρ⟩ := hw ρ
    exact ⟨min e c,lt_min he hc,min_le_left ..,fun ε hε =>
      hρ ε ⟨hε.1,hε.2.trans (min_le_right ..)⟩⟩
  refine ⟨R,e,(min_le_right ..).trans (min_le_right ..),H,fun ε hε => ?_⟩
  obtain ⟨_,_,_,ham⟩ := hs.amplitude
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_min_iff.mp hε.2).2
  obtain ⟨_,ht,_⟩ := ham ε ⟨hε.1,h₂⟩
  have hv := hu (show ε ∈ Ioc 0 b from ⟨hε.1,h₁⟩)
  have hflip := sign_invariant Q.odd.pos (hv.reference.normalized Q.odd.pos ht)
  exact ⟨hflip,fun _ hn _ hx => odd_vanish (H.2.1 ε hε).2.1.2.2.1 hflip hn hx⟩

theorem main_of_lattice (hs : UV.Shape D t) (hr : UV.Common D M μ)
    (he : e ≤ 1/5) (hc : Continuum (fun ε => UV.amplify (t ε) (μ ε)) S e)
    (hi : ∀ ε ∈ Ioc 0 e, Point.Invariant (UV.amplify (t ε) (μ ε)) Point.flipTest ∧
      ∀ (n : ℕ), Odd n → ∀ x ∈ Conf (Fin n) R3, S ε n x = 0)
    (hl : LatticeStatement (fun ε => UV.amplify (t ε) (μ ε)) e) : MainStatement := by
  have hp := hl.reflection hc he
  obtain ⟨b,hb,hrec⟩ := reconstruction_of_reference hs hr he hc hi hp
  obtain ⟨G,hG,h⟩ := hl
  exact ⟨_,S,b,hc.shrink hb.1 hb.2,fun ε hε => hp ε ⟨hε.1,hε.2.trans hb.2⟩,hrec,
    G,hG,fun ε hε => h ε ⟨hε.1,hε.2.trans hb.2⟩⟩

end ConformalQFT
