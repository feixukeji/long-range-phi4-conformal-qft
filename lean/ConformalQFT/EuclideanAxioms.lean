import ConformalQFT.Continuum
import ConformalQFT.KernelRP
import ConformalQFT.ClusterPoint
import ConformalQFT.ClusterKernel
import ConformalQFT.Stress
import ConformalQFT.Analytic
import ConformalQFT.Statement

/-! Euclidean axioms and consequences of the two radial spectral estimates. -/
open MeasureTheory Set
namespace ConformalQFT
open ConformalPhi4

variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}

omit [IsProbabilityMeasure ν] in
lemma one_point (hd : 0 < Δ) (hi : IsScaleInvariantField Δ ν)
    (hs : HasPointwiseCorrelations ν S) (x : Fin 1 → R3) : S 1 x = 0 := by
  have hx : x ∈ Conf (Fin 1) R3 := fun _ _ _ => Subsingleton.elim ..
  have he := Euclidean.scale hi hs 1 2 (by norm_num) x hx
  have ht := euclidean hi hs 1 (LinearIsometryEquiv.refl ℝ R3) (x 0) x hx
  have hh : (fun i => (2:ℝ) • x i) =
      fun i => (LinearIsometryEquiv.refl ℝ R3) (x i) + x 0 := by
    funext i
    rw [Subsingleton.elim i 0,two_smul]
    rfl
  rw [hh,ht,Nat.cast_one,one_mul,← one_mul (S 1 x)] at he
  have h : (2:ℝ)^(-Δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hd)
  simpa only [one_mul] using (mul_eq_zero.mp (show ((1:ℝ) - 2^(-Δ)) * S 1 x = 0 by
    rw [sub_mul]; linarith)).resolve_left (sub_ne_zero.mpr h.ne')

theorem os_of_spectrum (hd : Δ ∈ Ioo (1/50:ℝ) 1)
    (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (hb : Flow.FC.NearestNeighborBound Δ S)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hp : ReflectionPositive ν) (hg : Radial.Spectrum Δ S) : OS ν S := by
  have hd₀ : 0 < Δ := (by norm_num : (0:ℝ) < 1/50).trans hd.1
  exact ⟨empty_value hs,tempered_of_correlations hs,growth _ he,
    euclidean hi hs,kernel_positive hi hs hp,symmetric hs,
    cluster_kernel hi hs ⟨hd₀,hd.2⟩ hb
      (Radial.points_cluster hi hs hd hb (empty_value hs) (one_point hd₀ hi hs) hg)⟩

end ConformalQFT
