import ConformalQFT.WeakPositive
import ConformalQFT.SpinFieldBound

/-! Compactly supported tests become finite-coordinate observables at every
fixed lattice spacing. Only bounded continuous functions of these coordinates
are needed to test positivity of the limiting law. -/
open MeasureTheory Set Filter Topology
open scoped ComplexOrder ComplexConjugate
namespace ConformalQFT.Lattice
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1200000

def sampled (Δ Λ : ℝ) (f : Test) (σ : Spin) :=
  ∑' z : Site, Λ^(Δ-3) * σ z * f (Λ⁻¹ • embed z)

lemma sample_finite {Λ : ℝ} (hΛ : 0 < Λ) {f : Test} (hf : HasCompactSupport f) :
    ∃ n : ℕ, ∀ z : Site, f (Λ⁻¹ • embed z) ≠ 0 → z ∈ ball n := by
  obtain ⟨r,hr⟩ := hf.isCompact.isBounded.subset_closedBall (0:R3)
  obtain ⟨n,hn⟩ := exists_nat_ge (3 * (Λ*r))
  refine ⟨n,fun z hz => ?_⟩
  have he := mem_closedBall_zero_iff.mp (hr (subset_tsupport f hz))
  rw [norm_smul_of_nonneg (by positivity),inv_mul_le_iff₀ hΛ] at he
  have hd : distance z ≤ n := by
    exact_mod_cast (SpinField.distance_le z).trans
      ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3)).trans hn)
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_,hd⟩
  have hi : (z i).natAbs ≤ distance z :=
    Finset.single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

lemma sample_continuous (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) {f : Test}
    (hf : HasCompactSupport f) : Continuous (sampled Δ Λ f) := by
  obtain ⟨n,hn⟩ := sample_finite hΛ hf
  have he : sampled Δ Λ f = fun σ : Spin =>
      ∑ z ∈ ball n, Λ^(Δ-3) * σ z * f (Λ⁻¹ • embed z) := by
    funext σ
    exact tsum_eq_sum fun z hz => by rw [not_imp_comm.mp (hn z) hz, mul_zero]
  rw [he]
  fun_prop

lemma sample_local (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (f : LocalTest Plane.time.side)
    (σ τ : Spin) (h : ∀ z : Site, 0 < z 0 → σ z = τ z) :
    sampled Δ Λ f.val σ = sampled Δ Λ f.val τ := by
  refine tsum_congr fun z => ?_
  by_cases hz : f.val (Λ⁻¹ • embed z) = 0
  · rw [hz,mul_zero,mul_zero]
  have hx := (Plane.time_side _).mp (f.property.2 (subset_tsupport f.val hz))
  change 0 < Λ⁻¹ * (z 0 : ℝ) at hx
  have ht := pos_of_mul_pos_right hx (inv_pos.mpr hΛ).le
  rw [h z (by exact_mod_cast ht)]

lemma sample_reflect {R : Site → Site} (hr : Function.Involutive R)
    (ht : ∀ z, Plane.time.θ (embed z) = embed (R z)) (Δ Λ : ℝ) (f : Test) (σ : Spin) :
    sampled Δ Λ (Plane.time.test f) σ = sampled Δ Λ f (σ ∘ R) := by
  let e : Site ≃ Site := ⟨R,R,hr,hr⟩
  have he (x) : Plane.time.θ x = Plane.time.linear x := by
    simp [Plane.θ,Plane.shift,Plane.time]
  unfold sampled
  conv_lhs => rw [← e.tsum_eq]
  refine tsum_congr fun z => ?_
  have hz := ht (R z)
  rw [hr,he] at hz
  simp only [show e z = R z from rfl,Plane.test_apply,he,map_smul,hz,Function.comp_apply]

theorem SpinPositive.scaling {π : State} [IsProbabilityMeasure π] {ν : Law}
    [IsProbabilityMeasure ν] {Δ : ℝ} {R : Site → Site}
    (hp : SpinPositive R π) (hr : Function.Involutive R)
    (ht : ∀ z, Plane.time.θ (embed z) = embed (R z))
    (hw : ScalingLimit Δ π ν) (hi : IsScaleInvariantField Δ ν) :
    ReflectionPositive ν := by
  obtain ⟨X,hX,hlim⟩ := hw
  refine reflection_of_characters ν (Plane.preserves hi) (all_planes hi ?_)
  intro n f a F
  let G (φ : Config) := conj (F (Plane.time.reflect φ)) * F φ
  have hf : Continuous F :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (character_continuous (f i).val)
  have hg : Continuous G :=
    (Complex.continuous_conj.comp (hf.comp (act_continuous Plane.time.test))).mul hf
  let M := ∑ j, ‖a j‖
  have hn (φ) : ‖F φ‖ ≤ M := (norm_sum_le ..).trans
    (Finset.sum_le_sum fun i _ => by
      rw [norm_mul,character,Complex.norm_exp_ofReal_mul_I,mul_one])
  have hb (φ) : ‖G φ‖ ≤ M*M := by
    unfold G
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (hn _) (hn _) (norm_nonneg _) ((norm_nonneg _).trans (hn φ))
  have hμ : ∀ᶠ Λ in atTop, IsProbabilityMeasure (π.map (X Λ)) :=
    (eventually_gt_atTop 0).mono fun _ hΛ =>
      Measure.isProbabilityMeasure_map (hX _ hΛ).1.aemeasurable
  suffices 0 ≤ ∫ φ, G φ ∂ν from
    ⟨(Complex.nonneg_iff.mp this).2.symm,(Complex.nonneg_iff.mp this).1⟩
  refine weak_positive hμ hlim G hg hb ?_
  filter_upwards [eventually_gt_atTop 0] with Λ hΛ
  let B (σ : Spin) := ∑ i, a i * phase (sampled Δ Λ (f i).val σ)
  have hc : Continuous B := continuous_finsetSum _ fun i _ => continuous_const.mul
    ((show Continuous phase by unfold phase; fun_prop).comp
      (sample_continuous Δ hΛ (f i).property.1))
  have ho : OnPositive B := fun σ τ h => Finset.sum_congr rfl fun i _ => by
    rw [sample_local Δ hΛ (f i) σ τ h]
  have hM (σ) : ‖B σ‖ ≤ M := (norm_sum_le ..).trans
    (Finset.sum_le_sum fun i _ => by rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I,mul_one])
  rw [integral_map (hX _ hΛ).1.aemeasurable hg.aestronglyMeasurable]
  refine (hp B hc ho M hM).trans_eq (integral_congr_ae ?_)
  filter_upwards [(hX _ hΛ).2] with σ hσ
  have he (g : Test) : X Λ σ g = sampled Δ Λ g σ := (hσ g).tsum_eq.symm
  have h₁ : F (Plane.time.reflect (X Λ σ)) = B (σ ∘ R) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change a i * phase (X Λ σ (Plane.time.test (f i).val)) = _
    rw [he,sample_reflect hr ht]
  have h₂ : F (X Λ σ) = B σ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change a i * phase (X Λ σ (f i).val) = _
    rw [he]
  simp only [G,h₁,h₂]

end
end ConformalQFT.Lattice
