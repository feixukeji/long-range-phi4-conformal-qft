import ConformalQFT.MeshSchurLength

/-! Spatial decay after integration in length. A displacement larger than
`41` forces the contributing lengths above the starting mesh scale. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Shell
open scoped SchwartzMap ContDiff FourierTransform

open private Shell.tail_bound from ConformalQFT.ShellSpatial

namespace Schur

noncomputable def reach (z : R3) := max 1 (‖z‖ / 41)

lemma reach_one (z : R3) : 1 ≤ reach z := le_max_left ..

private lemma tail_on {T q C : ℝ} (hq : 1 ≤ q) (hT : 0 < T) (hC : 0 ≤ C)
    {A : Set ℝ} (hA : MeasurableSet A) {f : ℝ → ℝ}
    (hz : ∀ ℓ ∈ A, ℓ ≤ T → f ℓ = 0) (hf : ∀ ℓ > T, |f ℓ| ≤ C * ℓ^(-q)) :
    |∫ ℓ in A, f ℓ / ℓ| ≤ C * T^(-q) := by
  have he (ℓ : ℝ) : A.indicator (fun t => f t / t) ℓ = A.indicator f ℓ / ℓ := by
    by_cases h : ℓ ∈ A <;> simp [h]
  have hu : (∫ ℓ in A, f ℓ / ℓ) = ∫ ℓ in Ioi T, A.indicator f ℓ / ℓ := by
    rw [← integral_indicator hA]
    simp_rw [he]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ℓ hℓ => ?_
    by_cases h : ℓ ∈ A
    · rw [indicator_of_mem h, hz ℓ h (le_of_not_gt hℓ), zero_div]
    rw [indicator_of_notMem h, zero_div]
  rw [hu]
  refine Shell.tail_bound hq hT hC fun ℓ hℓ => ?_
  by_cases h : ℓ ∈ A
  · rw [indicator_of_mem h]
    exact hf ℓ hℓ
  have := hT.trans hℓ
  rw [indicator_of_notMem h, abs_zero]
  positivity

variable {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

include hs in
private lemma scaled_range {H u : ℝ} (hH : 0 < H) {c : Site → ℝ}
    (hc : ∀ z, u < (distance z : ℝ) → c z = 0)
    {m n : ℕ} (a : Fin m → R3) (b : Fin n → R3) {x y : R3}
    (hxy : H⁻¹ * u + 40*H⁻¹ < ‖x-y‖) :
    mixed m n a b (liftCov K H⁻¹ c) x y = 0 := by
  refine mixed_liftCov_range hs (inv_pos.mpr hH) (fun z hz => hc z ?_) a b hxy
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hH.le)] at hz
  exact (lt_of_mul_lt_mul_left hz (inv_nonneg.mpr hH.le)).trans_le (embed_le z)

include hs hB hF in
lemma fluctuation_range {s L : ℝ} (h : s ∈ Ioo (0:ℝ) 1) (hL : 1 ≤ L) (Δ : ℝ) (k : ℕ)
    {m n : ℕ} (a : Fin m → R3) (b : Fin n → R3) (x y : R3)
    (hxy : L/32 + 40*spacing L k < ‖x-y‖) :
    mixed m n a b (liftCov K (spacing L k) (fluctuation F s Δ L k)) x y = 0 := by
  have hp := pow_pos (zero_lt_one.trans_le hL) k
  refine scaled_range hs hp (Shell.fluctuation_range hB hF h Δ hL k) a b ?_
  rw [pow_succ, ← mul_div_assoc, inv_mul_cancel_left₀ hp.ne']
  exact hxy

include hs hr hn in
/-- For the first mesh, bound the whole length integral by the full
variance. This retains the diagonal from lengths below one. -/
private lemma first_layer (m n : ℕ) (hm : m ≤ 10) (hn' : n ≤ 10) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ Δ : ℝ,
    ∀ a : Fin m → R3, ∀ b : Fin n → R3, (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
    ∀ x y : R3, |mixed m n a b (liftCov K (spacing L 0) (fluctuation F s Δ L 0)) x y| ≤ C := by
  obtain ⟨C, hc, he⟩ := mixed_kernel_unit hs hr F m n hm hn'
  obtain ⟨_, _, V, hv, hb⟩ := variance_bound
  refine ⟨C*V, by positivity, fun s h L _ Δ a b ha hbb x y => ?_⟩
  have h₁ : s ∈ Ioo (3/4:ℝ) 1 := ⟨h.1, by linarith [h.2]⟩
  have h₀ : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.1], h₁.2⟩
  obtain ⟨hi, hu⟩ := kernel_partition h₁ F.continuous.measurable hn 0
  have hpos : ∀ᵐ ℓ ∂MeasureTheory.volume.restrict (Ioi (0:ℝ)), 0 ≤ kernel F s ℓ 0 / ℓ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun ℓ hℓ => div_nonneg ?_ (le_of_lt hℓ)
    simpa using Shell.positive F h₀ (show 0 < ℓ from hℓ) (fun _ : Fin 1 => 0) (fun _ => 1)
  simp only [spacing, pow_zero, inv_one, fluctuation, lower, if_true]
  rw [mixed_block hs hn h₁ Δ L 0 Ioc_subset_Ioi_self, pow_zero, Real.one_rpow, one_mul,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (Integrable.const_mul
    (hi.mono_set Ioc_subset_Ioi_self) C)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun ℓ hℓ => ?_)).trans ?_
  · have hl : 0 < ℓ := hℓ.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (he s h₀ ℓ hl a b ha hbb x y) hl.le
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((setIntegral_mono_set hi hpos
      (ae_of_all _ fun _ hℓ => hℓ.1)).trans ?_) hc.le
    rw [hu, full_zero]
    exact (hb s h₁).2.2.2

include hs hr hB hF hn in
theorem fluctuation_decay (m n : ℕ) (hm : m ≤ 10) (hn' : n ≤ 10) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ,
    ∀ a : Fin m → R3, ∀ b : Fin n → R3, (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
    ∀ x y : R3,
    |mixed m n a b (liftCov K (spacing L k) (fluctuation F s ((3-2*s)/2) L k)) x y| ≤
      C * reach (x-y)^(-(3-2*s+((m+n:ℕ):ℝ))) := by
  obtain ⟨U, hu, hunit⟩ := first_layer hs hr hn m n hm hn'
  obtain ⟨C, hc, he⟩ := mixed_kernel_decay hs hr F m n hm hn'
  refine ⟨C+U, by positivity, fun s h L hL k a b ha hb x y => ?_⟩
  let r := reach (x-y)
  let q := 3-2*s+((m+n:ℕ):ℝ)
  let H := L^k
  let f (ℓ : ℝ) := mixed m n a b (liftCov K H⁻¹ (kernel F s ℓ)) x y
  have h₁ : s ∈ Ioo (3/4:ℝ) 1 := ⟨h.1, by linarith [h.2]⟩
  have h₀ : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.1], h₁.2⟩
  have hq : 1 ≤ q := by unfold q; linarith [h.2, Nat.cast_nonneg (α := ℝ) (m+n)]
  have hr1 : 1 ≤ r := reach_one _
  have hH : 1 ≤ H := one_le_pow₀ hL
  have hp := zero_lt_one.trans_le hH
  have ht : H ≤ H*r := le_mul_of_one_le_right hp.le hr1
  by_cases hshort : k = 0 ∧ r = 1
  · obtain ⟨rfl, heq⟩ := hshort
    rw [show reach (x-y) = 1 from heq, Real.one_rpow, mul_one]
    exact (hunit s h L hL _ a b ha hb x y).trans (le_add_of_nonneg_left hc.le)
  have hz (ℓ : ℝ) (hl : ℓ ∈ Ioc (lower L k) (L^(k+1))) (hℓ : ℓ ≤ H*r) : f ℓ = 0 := by
    have hdist : r = ‖x-y‖/41 := by
      rcases max_choice (1:ℝ) (‖x-y‖/41) with heq | heq
      · have hk : k ≠ 0 := fun hk => hshort ⟨hk, heq⟩
        have hl' : H < ℓ := by simpa only [lower, if_neg hk] using hl.1
        rw [show r = 1 from heq, mul_one] at hℓ
        exact (hl'.not_ge hℓ).elim
      · exact heq
    have he' := (lower_nonneg hL k).trans_lt hl.1
    refine scaled_range hs hp (finite_range hB hF h₀ he') a b ?_
    have hi := (inv_mul_le_iff₀ hp).mpr hℓ
    rw [← mul_div_assoc]
    linarith [inv_le_one_of_one_le₀ hH]
  have hf (ℓ : ℝ) (hl : H*r < ℓ) : |f ℓ| ≤ C * H^(m+n) * ℓ^(-q) :=
    he s ⟨h.1.le,h.2⟩ ℓ (hH.trans (ht.trans hl.le)) H hp a b ha hb x y
  have hA : Ioc (lower L k) (L^(k+1)) ⊆ Ioi (0:ℝ) :=
    Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (lower_nonneg hL k))
  rw [fluctuation, mixed_block hs hn h₁ _ L k hA, abs_mul,
    show 2*((3-2*s)/2) = 3-2*s by ring, abs_of_pos (Real.rpow_pos_of_pos hp _)]
  refine (mul_le_mul_of_nonneg_left (tail_on hq (hp.trans_le ht) (by positivity)
    measurableSet_Ioc hz hf) (Real.rpow_nonneg hp.le _)).trans ?_
  have hrp := zero_lt_one.trans_le hr1
  calc
    _ = C * r^(-q) := by
      rw [Real.mul_rpow hp.le hrp.le, ← Real.rpow_natCast H (m+n),
        show H^(3-2*s) * (C * H^((m+n:ℕ):ℝ) * (H^(-q) * r^(-q))) =
          C * (H^(3-2*s) * H^((m+n:ℕ):ℝ) * H^(-q)) * r^(-q) by ring,
        ← Real.rpow_add hp, ← Real.rpow_add hp, show 3-2*s+((m+n:ℕ):ℝ) + -q = 0 from
          add_neg_cancel q, Real.rpow_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hu.le) (by positivity)

end Schur
end ConformalQFT.Lattice.Mesh
