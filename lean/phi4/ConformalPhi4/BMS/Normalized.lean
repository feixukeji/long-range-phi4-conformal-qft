import ConformalPhi4.UV.Main
import ConformalPhi4.TheoremDPoint

/-! Transfer the two quantitative conclusions of Theorem 1.1 to the same
normalized law and the same point functions as the ultraviolet limit. -/

open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV
open BMS

lemma local_densities {ν : Law} {S : Correlations} (h : HasPointwiseCorrelations ν S)
    (n : ℕ) : LocallyIntegrable (S n) := by
  intro x
  let b (i : Fin n) : ContDiffBump (x i) := ⟨1,2,one_pos,one_lt_two⟩
  let f (i : Fin n) := (b i).hasCompactSupport.toSchwartzMap (b i).contDiff
  refine ⟨Metric.closedBall x 1,Metric.closedBall_mem_nhds _ one_pos,
    (h.integrable n f).integrableOn.congr_fun ?_ measurableSet_closedBall⟩
  intro y hy
  have he (i : Fin n) : f i (y i) = 1 :=
    (b i).one_of_mem_closedBall (Metric.mem_closedBall.mpr
      ((dist_le_pi_dist y x i).trans (Metric.mem_closedBall.mp hy)))
  simp only [he,Finset.prod_const_one,one_mul]

lemma rescale_neighbors {t Δ : ℝ} {S : Correlations} (ht : 0 < t)
    (h : NearestNeighborBound Δ S) : NearestNeighborBound Δ (rescale t S) := by
  intro n hn
  obtain ⟨C,hC,hb⟩ := h n hn
  refine ⟨t^n*C,by positivity,fun x hx => ?_⟩
  rw [rescale,abs_mul,abs_of_pos (pow_pos ht n),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x hx) (pow_pos ht n).le

lemma amplify_schwartz {ν : Law} (t : ℝ)
    (h : ∀ f : 𝓢(R3,ℝ), Integrable (fun φ => Real.exp (φ f)) ν) :
    ∀ f : 𝓢(R3,ℝ), Integrable (fun φ => Real.exp (φ f)) (amplify t ν) := by
  intro f
  rw [amplify,integrable_map_measure
    (WeakDual.eval_continuous f).rexp.aestronglyMeasurable (amplitude_meas _).aemeasurable]
  simpa only [Function.comp_def,amplitude_ev] using h (t • f)

theorem Common.normalizedPoints {D : DCutoff} {t : ℝ → ℝ} {σ : Mollifier R3}
    {M : NoiseBasis σ} {μ : ℝ → Law} (h : Common D M μ) (hs : Shape D t) :
    ∃ e > (0 : ℝ), ∀ ε ∈ Ioc 0 e,
      let Δ := scalingDimension ε
      let ν := amplify (t ε) (μ ε)
      ∃ S : Correlations, IsProbabilityMeasure ν ∧ Conclusions Δ ν S ∧
        (∀ n, LocallyIntegrable (S n)) ∧
        NearestNeighborBound Δ S ∧ ∀ f : 𝓢(R3,ℝ), Integrable (fun φ => Real.exp (φ f)) ν := by
  obtain ⟨l,hl⟩ := pointCases D hs.nonzero M
  obtain ⟨Q,hq,U,hq'⟩ := h l
  obtain ⟨_,_,_,ht⟩ := hs.amplitude
  apply mem_nhdsGT_iff_exists_Ioc_subset.mp
  filter_upwards [hq',hl Q hq U,Ioc_mem_nhdsGT (show (0:ℝ)<1/5 by norm_num)]
    with ε he hε hr
  obtain ⟨_,hpos,_⟩ := ht ε hr
  have hv := he.reference.normalized Q.odd.pos hpos
  have hp := hv.1
  obtain ⟨A,_,C,B,g,m,F,⟨d⟩⟩ := he
  obtain ⟨hi,hn,_,S,hS,hG,hb⟩ := hε d
  exact ⟨rescale (t ε) S,hp,
    ⟨amplitude_invariant _ hi,amplitude_nonGaussian hpos hn,rescale_correlations _ hS,
      Determined.momentDetermined hv.2.2.1.1,rescale_conformal _ hG⟩,
    local_densities (rescale_correlations _ hS),rescale_neighbors hpos hb,
    amplify_schwartz _ d.toWardCase.schwartz.1⟩

end ConformalPhi4.Flow.FC.UV
