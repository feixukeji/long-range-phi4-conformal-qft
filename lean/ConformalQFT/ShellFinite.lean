import ConformalQFT.ShellRange
import ConformalQFT.ShellBlocks
import ConformalQFT.ShellBump
import ConformalQFT.ShellSlice
import ConformalQFT.ShellDecay
import ConformalQFT.ShellContinuum

/-! Positive, finite-range lattice shells with a single radial cutoff for
the lattice and continuum. All frequency identities are in angular units. -/
open MeasureTheory Set Filter Topology
open scoped FourierTransform SchwartzMap Real
namespace ConformalQFT.Lattice.Shell
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1400000

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} {s ℓ L : ℝ}

def sectionWeight (F : ℝ → ℝ) (s ℓ : ℝ) (p : R3) (η : ℝ) :=
  density s η * ℓ^2 * slice F ℓ (symbol p) η

lemma section_integrable (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ) :
    Integrable (Function.uncurry (sectionWeight F s ℓ))
      ((volume.restrict zone).prod (volume.restrict (Ioi 0))) := by
  obtain ⟨W,hi,hb⟩ := band_majorant F hs hℓ
  have : IsFiniteMeasure (volume.restrict zone) :=
    isFiniteMeasure_restrict.mpr zone_compact.measure_ne_top
  have hm : Measurable (Function.uncurry (sectionWeight F s ℓ)) := by
    have hd : Measurable (density s) := by unfold density mass; fun_prop
    refine ((hd.comp measurable_snd).mul_const _).mul (Measurable.tsum fun j => ?_)
    have hx := symbol_continuous.measurable
    exact (F.continuous.measurable.comp
      (show Measurable (fun q : R3 × ℝ => ℓ * radius (symbol q.1) q.2 j) by
        unfold radius freq angle; fun_prop)).pow_const 2
  refine (Integrable.comp_snd hi (volume.restrict zone)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
    with q hq
  exact hb _ hq _ (symbol_bounds q.1)

lemma multiplier_integrable (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ) :
    IntegrableOn (multiplier F s ℓ) zone :=
  (section_integrable F hs hℓ).integral_prod_left

theorem positive (F : 𝓢(ℝ,ℝ)) (hs : s ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ)
    {ι : Type} [Fintype ι] (x : ι → Site) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * kernel F s ℓ (x i-x j) :=
  fourier_pos (multiplier_integrable F hs hℓ) (fun _ _ => band_nonneg hs F ℓ _) x a

variable (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
  (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))

include hB hF in
theorem finite_range (hs : s ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ)
    (z : Site) (hz : ℓ/32 < distance z) : kernel F s ℓ z = 0 := by
  let G (p : R3) (η : ℝ) := sectionWeight F s ℓ p η * harmonic z p
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict zone).prod (volume.restrict (Ioi 0))) :=
    (section_integrable F hs hℓ).mul_bdd
      ((harmonic_continuous z).comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  have he (p) : multiplier F s ℓ p * harmonic z p = ∫ η in Ioi 0, G p η :=
    (integral_mul_const (harmonic z p) (sectionWeight F s ℓ p)).symm
  rw [kernel,fourier]
  simp_rw [he]
  rw [integral_integral_swap hi]
  have hzero (η : ℝ) : (∫ p in zone, G p η) = 0 := by
    unfold G sectionWeight
    simp only [mul_assoc,integral_const_mul]
    rw [slice_range (slice_expansion hB hF hℓ η) z hz hℓ.le,mul_zero,mul_zero]
  simp only [hzero,integral_zero,zero_div]

include hB hF in
theorem diagonal_below_one (hs : s ∈ Ioo (0:ℝ) 1) (hℓ : ℓ ∈ Ioc (0:ℝ) 1)
    (z : Site) (hz : z ≠ 0) : kernel F s ℓ z = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have hne : 0 < (z i).natAbs := Int.natAbs_pos.mpr hi
  have hz' := hne.trans_le (Finset.single_le_sum (f := fun i => (z i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hd : (1:ℝ) ≤ distance z := by exact_mod_cast hz'
  exact finite_range hB hF hs hℓ.1 z (by linarith [hℓ.2])

include hB hF in
theorem fluctuation_range (hs : s ∈ Ioo (0:ℝ) 1) (Δ : ℝ) (hL : 1 ≤ L) (k : ℕ)
    (z : Site) (hz : L^(k+1)/32 < distance z) : fluctuation F s Δ L k z = 0 := by
  rw [fluctuation,block,integral_eq_zero_of_ae,mul_zero]
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun ℓ hℓ => ?_
  have hl := lt_of_le_of_lt (lower_nonneg hL k) hℓ.1
  change kernel F s ℓ z / ℓ = 0
  rw [finite_range hB hF hs hl z (by linarith [hℓ.2]),zero_div]

/-- A fixed cutoff, independent of the exponent and the blocking factor.
The small-length mass in the first block is included in the covariance. -/
theorem shell_exists :
    ∃ F : 𝓢(ℝ,ℝ), (∀ x : ℝ, F (-x) = F x) ∧ 0 < F 0 ∧
      (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1 ∧
    ∀ s ∈ Ioo (3/4:ℝ) 1,
      (∀ r > (0:ℝ), (∫ ℓ in Ioi (0:ℝ), ℓ^(2*s) * profile F s (ℓ*r) / ℓ) = (r^2)^(-s)) ∧
      (∀ p ∈ zone, p ≠ 0 → (∫ ℓ in Ioi (0:ℝ), multiplier F s ℓ p / ℓ) = (symbol p)^(-s)) ∧
      (∀ ℓ > (0:ℝ), (∀ z, ℓ/32 < distance z → kernel F s ℓ z = 0) ∧
        ∀ (n : ℕ) (x : Fin n → Site) (a : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, a i * a j * kernel F s ℓ (x i-x j)) ∧
      ∀ L ≥ (1:ℝ), ∀ Δ : ℝ, covariance F s Δ L 0 0 = variance s ∧
        ∀ (k : ℕ) (z : Site),
          covariance F s Δ L k z =
            fluctuation F s Δ L k z + L^(-2*Δ) * covariance F s Δ L (k+1) z ∧
          (L^(k+1)/32 < distance z → fluctuation F s Δ L k z = 0) := by
  obtain ⟨B,F,_,_,hB,hF,h₁,h₂,h₃⟩ := profile_exists
  refine ⟨F,h₁,h₂,h₃,fun s hs => ?_⟩
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  have hm := F.continuous.measurable
  refine ⟨fun _ hr => (profile_partition hs' hr hm h₃).2,fun p hp hn => ?_,
    fun _ hℓ => ⟨finite_range hB hF hs' hℓ,fun _ => positive F hs' hℓ⟩,
    fun L hL Δ => ⟨?_,fun k z => ⟨split hs hm h₃ Δ hL k z,
      fluctuation_range hB hF hs' Δ hL k z⟩⟩⟩
  · exact (decomposition hs' hm h₃ p ((show 0 < 4 / π^2 * ‖p‖^2 by positivity).trans_le
      (symbol_lower hp))).2.2
  · rw [covariance_zero hs hm h₃,full_zero]

end
end ConformalQFT.Lattice.Shell
