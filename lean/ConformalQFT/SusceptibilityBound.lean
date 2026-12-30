import ConformalQFT.SpinField
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A finite susceptibility controls the second moment of every finite
linear combination of spins by its support size and coefficient bound. -/

open MeasureTheory ConformalPhi4
namespace ConformalQFT.Lattice.Susceptibility

variable {π : State}

private lemma translated_pair
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π) (x y : Site) :
    Integrable (fun σ => σ x * σ y) π ∧ (∫ σ, σ x * σ y ∂π) = pair π (y-x) := by
  have hi := (hp (y-x)).1
  constructor
  · simpa only [Function.comp_def, zero_add, sub_add_cancel] using
      (hs x).integrable_comp_of_integrable hi
  · have he := integral_map (μ := π) (hs x).measurable.aemeasurable
      (f := fun σ : Spin => σ 0 * σ (y-x)) (by fun_prop)
    rw [(hs x).map_eq] at he
    simpa only [pair, zero_add, sub_add_cancel] using he.symm

private lemma row_sum (hp : PairMoments π) (hχ : Summable (pair π))
    (E : Finset Site) (x : Site) :
    ∑ y ∈ E, pair π (y-x) ≤ ∑' z, pair π z := by
  have hb := hχ.sum_le_tsum (E.image (fun y => y-x)) (fun z _ => (hp z).2)
  rwa [Finset.sum_image (fun _ _ _ _ h => sub_left_injective h)] at hb

lemma second_moment
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π) (hχ : Summable (pair π))
    (E : Finset Site) (b : Site → ℝ) {M : ℝ} (hb : ∀ x, |b x| ≤ M) :
    Integrable (fun σ => (∑ x ∈ E, b x * σ x)^2) π ∧
      ∫ σ, (∑ x ∈ E, b x * σ x)^2 ∂π ≤ E.card * (M^2 * ∑' z, pair π z) := by
  let F (x y : Site) (σ : Spin) := b x * b y * (σ x * σ y)
  have hi (x y) : Integrable (F x y) π := (translated_pair hs hp x y).1.const_mul _
  have hj (x) : Integrable (fun σ => ∑ y ∈ E, F x y σ) π :=
    integrable_finsetSum _ fun y _ => hi x y
  have he (σ : Spin) : (∑ x ∈ E, b x * σ x)^2 = ∑ x ∈ E, ∑ y ∈ E, F x y σ := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_mul_mul_comm ..
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun x _ => hj x, ?_⟩
  rw [integral_finsetSum _ fun x _ => hj x]
  calc
    _ ≤ ∑ _x ∈ E, M^2 * ∑' z, pair π z := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [integral_finsetSum _ fun y _ => hi x y]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_sum hp hχ E x) (sq_nonneg M))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      unfold F
      rw [integral_const_mul, (translated_pair hs hp x y).2, sq]
      refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (hp _).2
      rw [abs_mul]
      exact mul_le_mul (hb x) (hb y) (abs_nonneg _) ((abs_nonneg _).trans (hb x))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The scaled support is contained in a lattice cube of cardinality `O(Λ³)`.
The bound includes the rounding of its radius, uniformly for real `Λ ≥ 1`. -/
lemma support_bound (f : Test) (hf : HasCompactSupport f) :
    ∃ C ≥ (0:ℝ), ∀ Λ : ℝ, 1 ≤ Λ → ∃ E : Finset Site,
      (∀ z, f (Λ⁻¹ • embed z) ≠ 0 → z ∈ E) ∧ (E.card:ℝ) ≤ C * Λ^3 := by
  obtain ⟨R,hR⟩ := hf.isBounded.exists_norm_le
  refine ⟨(2*|R|+3)^3, by positivity, fun Λ hΛ => ?_⟩
  let N := ⌈Λ * |R|⌉₊
  have hpos : 0 < Λ := zero_lt_one.trans_le hΛ
  refine ⟨cube N, fun z hz => ?_, ?_⟩
  · have h := hR _ (subset_tsupport f hz)
    rw [norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ hpos] at h
    have hn : ‖embed z‖ ≤ N := h.trans ((mul_le_mul_of_nonneg_left
      (le_abs_self R) hpos.le).trans (Nat.le_ceil _))
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp ?_)
    have hi : |(z i : ℝ)| ≤ ‖embed z‖ := PiLp.norm_apply_le (embed z) i
    exact_mod_cast hi.trans hn
  · have hc : (cube N).card = (2*N+1)^3 := by
      rw [cube, Fintype.card_piFinset_const, Int.card_Icc]
      congr 1
      omega
    have hn : (N : ℝ) < Λ * |R| + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [hc, ← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

private lemma scaling_power (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    Λ^3 * (Λ^(Δ-3))^2 = Λ^(-(3-2*Δ)) := by
  rw [← Real.rpow_natCast Λ 3, ← Real.rpow_mul_natCast hΛ.le, ← Real.rpow_add hΛ]
  congr 1
  push_cast
  ring

lemma field_bound {Δ : ℝ}
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π) (hχ : Summable (pair π))
    (X : ℝ → Spin → Config)
    (hX : ∀ Λ > 0, ∀ᵐ σ ∂π, ∀ f : Test, HasSum
      (fun z => Λ^(Δ-3) * σ z * f (Λ⁻¹ • embed z)) (X Λ σ f))
    (f : Test) (hf : HasCompactSupport f) :
    ∃ C : ℝ, ∀ Λ : ℝ, 1 ≤ Λ → Integrable (fun σ => (X Λ σ f)^2) π ∧
      ∫ σ, (X Λ σ f)^2 ∂π ≤ C * Λ^(-(3-2*Δ)) := by
  obtain ⟨B,hB,hE⟩ := support_bound f hf
  let M := SchwartzMap.seminorm ℝ 0 0 f
  let χ := ∑' z, pair π z
  have hχ0 : 0 ≤ χ := tsum_nonneg fun z => (hp z).2
  refine ⟨B * (M^2 * χ), fun Λ hΛ => ?_⟩
  have hpos : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨E,he,hc⟩ := hE Λ hΛ
  let b (z : Site) := Λ^(Δ-3) * f (Λ⁻¹ • embed z)
  have hb (z) : |b z| ≤ Λ^(Δ-3) * M := by
    unfold b
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f _) (by positivity)
  obtain ⟨hi, hm⟩ := second_moment hs hp hχ E b hb
  have heq : (fun σ => (X Λ σ f)^2) =ᵐ[π] fun σ => (∑ z ∈ E, b z * σ z)^2 := by
    filter_upwards [hX Λ hpos] with σ hσ
    refine congrArg (fun t : ℝ => t^2) ((hσ f).unique ?_)
    rw [show (∑ z ∈ E, b z * σ z) = ∑ z ∈ E, Λ^(Δ-3)*σ z * f (Λ⁻¹ • embed z) from
      Finset.sum_congr rfl fun z _ => mul_right_comm ..]
    refine hasSum_sum_of_ne_finset_zero fun z hz => ?_
    rw [show f (Λ⁻¹ • embed z) = 0 from by_contra fun h => hz (he z h), mul_zero]
  refine ⟨hi.congr heq.symm, (integral_congr_ae heq).le.trans (hm.trans ?_)⟩
  change (E.card:ℝ) * ((Λ^(Δ-3) * M)^2 * χ) ≤ _
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (Λ^(Δ-3) * M)^2 * χ)).trans_eq ?_
  rw [← scaling_power Δ hpos]
  ring

end ConformalQFT.Lattice.Susceptibility
