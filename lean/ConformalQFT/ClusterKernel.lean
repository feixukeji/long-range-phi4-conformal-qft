import ConformalQFT.OSDefinitions
import ConformalQFT.Tempered
import ConformalQFT.ClusterKernelTail

/-! OS E4: passing from clustering at separated points to arbitrary complex
Schwartz kernels. -/

open ConformalPhi4 MeasureTheory Filter Topology
namespace ConformalQFT
open ClusterKernel

/-- On `2‖(x,y)‖ + 1 ≤ ‖a‖`, every cross-group distance is at least one.
Dominated convergence applies there. On the complement the extra decay of the
tests compensates for the shift of the correlation density. -/
theorem cluster_kernel {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (hd : Δ ∈ Set.Ioo (0:ℝ) 1) (hn : Flow.FC.NearestNeighborBound Δ S)
    (h : ∀ (n m : ℕ) (x : Fin n → R3) (y : Fin m → R3), x ∈ Conf (Fin n) R3 → y ∈ Conf (Fin m) R3 →
      Tendsto (fun a : R3 => S (n+m) (Fin.append x (fun i => y i + a))) (cocompact R3)
        (𝓝 (S n x * S m y))) : E4 S := by
  intro n m f g
  let L (z : Pair n m) := (f z.1 * (S n z.1 : ℂ)) * (g z.2 * (S m z.2 : ℂ))
  have he : ∫ z, L z = smeared S f * smeared S g :=
    integral_prod_mul (fun x => f x * (S n x : ℂ)) (fun y => g y * (S m y : ℂ))
  have hx : ∀ᵐ z : Pair n m, z.1 ∈ Conf (Fin n) R3 :=
    Measure.quasiMeasurePreserving_fst.ae (Point.ae_conf n)
  have hy : ∀ᵐ z : Pair n m, z.2 ∈ Conf (Fin m) R3 :=
    Measure.quasiMeasurePreserving_snd.ae (Point.ae_conf m)
  have hlim : ∀ᵐ z : Pair n m,
      Tendsto (fun a => mainPart S f g a z) (cocompact R3) (𝓝 (L z)) := by
    filter_upwards [hx, hy] with z hzx hzy
    have ht := ((Complex.continuous_ofReal.tendsto _).comp (h n m z.1 z.2 hzx hzy)).const_mul
      (f z.1 * g z.2)
    have heq : L z = f z.1 * g z.2 * ((S n z.1 * S m z.2 : ℝ) : ℂ) := by
      unfold L
      rw [Complex.ofReal_mul]
      ring
    rw [heq]
    refine ht.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually
      (eventually_ge_atTop (2 * ‖z‖ + 1))] with a ha
    exact (Set.indicator_of_mem (show z ∈ region n m a from ha) (integrand S f g a)).symm
  obtain ⟨B,hB,hb⟩ := main_bound hi hs hd hn f g
  have hm (a : R3) : AEStronglyMeasurable (mainPart S f g a) volume :=
    (integrand_meas hs f g a).indicator (region_meas n m a)
  have : (cocompact R3).IsCountablyGenerated := by
    rw [← comap_dist_left_atTop_eq_cocompact (0 : R3)]
    infer_instance
  have hmain := tendsto_integral_filter_of_dominated_convergence (F := mainPart S f g)
    B (Eventually.of_forall hm) (Eventually.of_forall hb) hB hlim
  obtain ⟨hti,ht⟩ := tail_limit hs f g
  have hsum := hmain.add ht
  rw [add_zero, he] at hsum
  refine hsum.congr fun a => ?_
  rw [← integral_add (hB.mono' (hm a) (hb a)) (hti a)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change mainPart S f g a z + tailPart S f g a z = integrand S f g a z
  by_cases hz : z ∈ region n m a <;> simp [mainPart, tailPart, hz]

end ConformalQFT
