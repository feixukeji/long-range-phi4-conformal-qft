import ConformalQFT.ClusterKernelBounds

/-! Geometry and domination on the part of the integral with no short
cross-group distances. -/

open ConformalPhi4 MeasureTheory Filter Topology Set
namespace ConformalQFT.ClusterKernel
open Point KernelRP
noncomputable section

variable {n m : ℕ} {ν : Law} {S : Moments} {Δ : ℝ}

abbrev Pair (n m : ℕ) := Tuples n × Tuples m

def shifted (a : R3) (z : Pair n m) : Tuples (n+m) :=
  Fin.append z.1 (fun j => z.2 j + a)

lemma preserves (a : R3) :
    MeasurePreserving (shifted (n := n) (m := m) a) volume volume := by
  have hθ : MeasurePreserving timePlane.θ volume volume := by
    have he : timePlane.θ = timePlane.linear := by
      funext x
      rw [Plane.θ, Plane.shift, show timePlane.offset = 0 from rfl]
      simp
    rw [he]
    exact timePlane.linear.measurePreserving
  have hx : MeasurePreserving (fun x : Tuples n => timePlane.θ ∘ x) volume volume :=
    volume_preserving_pi fun _ => hθ
  have hy := measurePreserving_add_right (volume : Measure (Tuples m)) (fun _ => a)
  have ht := (glue_preserves n m).comp (hx.prod hy)
  have he : glue ∘ Prod.map (fun x : Tuples n => timePlane.θ ∘ x)
      (fun y : Tuples m => y + (fun _ => a)) = shifted a := by
    funext z
    simp only [glue, shifted, Function.comp_def, Prod.map, timePlane.involutive _]
    rfl
  rw [he] at ht
  exact ht

def region (n m : ℕ) (a : R3) : Set (Pair n m) := {z | 2 * ‖z‖ + 1 ≤ ‖a‖}

lemma region_meas (n m : ℕ) (a : R3) : MeasurableSet (region n m a) :=
  measurableSet_le (by fun_prop) measurable_const

lemma shifted_norm (a : R3) (z : Pair n m) : ‖shifted a z‖ ≤ ‖z‖ + ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    rw [shifted, Fin.append_left]
    exact (norm_le_pi_norm _ i).trans
      ((norm_fst_le z).trans (le_add_of_nonneg_right (norm_nonneg _)))
  | right i =>
    rw [shifted, Fin.append_right]
    exact (norm_add_le _ _).trans (add_le_add_left
      ((norm_le_pi_norm _ i).trans (norm_snd_le z)) _)

private lemma cross {a : R3} {z : Pair n m} (hz : z ∈ region n m a)
    (i : Fin n) (j : Fin m) : 1 ≤ ‖z.1 i - (z.2 j + a)‖ := by
  have h₁ := (norm_le_pi_norm _ i).trans (norm_fst_le z)
  have h₂ := (norm_le_pi_norm _ j).trans (norm_snd_le z)
  have h₃ : ‖a‖ ≤ ‖z.1 i - z.2 j‖ + ‖z.1 i - (z.2 j + a)‖ := by
    refine le_trans (le_of_eq ?_) (norm_sub_le (z.1 i - z.2 j) (z.1 i - (z.2 j + a)))
    exact congrArg norm (by abel)
  change 2 * ‖z‖ + 1 ≤ ‖a‖ at hz
  linarith [norm_sub_le (z.1 i) (z.2 j)]

private lemma envelope_split (hd : 0 < Δ) {a : R3} {z : Pair n m} (hz : z ∈ region n m a) :
    envelope Δ (shifted a z) ≤ envelope Δ z.1 * envelope Δ z.2 := by
  have he (i : Fin n) (j : Fin m) : edge Δ (z.1 i - (z.2 j + a)) = 1 :=
    max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (cross hz i j) (neg_nonpos.mpr hd.le))
  unfold envelope
  rw [Fin.prod_univ_add]
  refine mul_le_mul (Finset.prod_le_prod (fun _ _ => zero_le_one.trans (peak_one ..)) ?_)
    (Finset.prod_le_prod (fun _ _ => zero_le_one.trans (peak_one ..)) ?_)
    (Finset.prod_nonneg fun _ _ => zero_le_one.trans (peak_one ..))
    (Finset.prod_nonneg fun _ _ => zero_le_one.trans (peak_one ..))
  · intro i _
    refine Finset.sup'_le _ _ fun j _ => ?_
    cases j using Fin.addCases with
    | left j =>
      rw [shifted, Fin.append_left, Fin.append_left]
      exact edge_le_peak ..
    | right j =>
      rw [shifted, Fin.append_left, Fin.append_right, he]
      exact peak_one ..
  · intro i _
    refine Finset.sup'_le _ _ fun j _ => ?_
    cases j using Fin.addCases with
    | left j =>
      rw [shifted, Fin.append_right, Fin.append_left, edge, norm_sub_rev]
      exact (he j i).le.trans (peak_one ..)
    | right j =>
      rw [shifted, Fin.append_right, Fin.append_right, add_sub_add_right_eq_sub]
      exact edge_le_peak ..

def integrand (S : Moments) (f : Kernel n) (g : Kernel m) (a : R3) (z : Pair n m) :=
  f z.1 * g z.2 * (S (n+m) (shifted a z) : ℂ)

lemma integrand_meas (hs : HasPointwiseCorrelations ν S) (f : Kernel n) (g : Kernel m)
    (a : R3) : AEStronglyMeasurable (integrand S f g a) volume := by
  have h := (Tempered.measurable_corr hs (n+m)).comp_quasiMeasurePreserving
    (preserves (n := n) (m := m) a).quasiMeasurePreserving
  exact ((f.continuous.comp continuous_fst).mul
    (g.continuous.comp continuous_snd)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable h)

def mainPart (S : Moments) (f : Kernel n) (g : Kernel m) (a : R3) :=
  (region n m a).indicator (integrand S f g a)

theorem main_bound (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (hd : Δ ∈ Ioo (0:ℝ) 1) (hn : Flow.FC.NearestNeighborBound Δ S)
    (f : Kernel n) (g : Kernel m) :
    ∃ B : Pair n m → ℝ, Integrable B ∧ ∀ a, ∀ᵐ z, ‖mainPart S f g a z‖ ≤ B z := by
  obtain ⟨C,hC,hb⟩ := correlation_bound hi hs hn (n+m)
  let B (z : Pair n m) := C * ((‖f z.1‖ * envelope Δ z.1) * (‖g z.2‖ * envelope Δ z.2))
  refine ⟨B, ((envelope_integrable hd f).mul_prod (envelope_integrable hd g)).const_mul C,
    fun a => ?_⟩
  filter_upwards [(preserves (n := n) (m := m) a).quasiMeasurePreserving.ae (ae_conf (n+m))]
    with z hz
  unfold mainPart B
  by_cases h : z ∈ region n m a
  · rw [indicator_of_mem h, integrand, norm_mul, norm_mul, Complex.norm_real]
    have h' := (hb _ hz).trans (mul_le_mul_of_nonneg_left (envelope_split hd.1 h) hC)
    exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ ‖f z.1‖ * ‖g z.2‖)).trans_eq (by ring)
  · rw [indicator_of_notMem h, norm_zero]
    have := zero_le_one.trans (envelope_one Δ z.1)
    have := zero_le_one.trans (envelope_one Δ z.2)
    positivity

end
end ConformalQFT.ClusterKernel
