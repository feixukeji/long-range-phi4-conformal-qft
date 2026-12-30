import ConformalQFT.MeshFrequencies
import ConformalQFT.ShellWeighted
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Spectral coefficients of the terminal field in final units. The twist
keeps the rescaled momentum away from zero, uniformly in the mesh. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Shell
open scoped Real FourierTransform SchwartzMap

noncomputable def terminal (F : ℝ → ℝ) (s : ℝ) (q H : ℕ) (k : Site) :=
  (q:ℝ)⁻¹^3 * ((H:ℝ)^(2*s))⁻¹ * ∫ r in Ioi (H:ℝ), multiplier F s r (momentum (q*H) k) / r

lemma momentum_scale (q : ℕ) {H : ℕ} (hH : Odd H) (k : Site) :
    (H:ℝ) • momentum (q*H) k = momentum q k := by
  have hp : (H:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.pos.ne'
  ext i
  change (H:ℝ) * (2*π/((q*H:ℕ):ℝ) * _) = 2*π/(q:ℝ) * _
  rw [Nat.cast_mul, ← div_div, ← mul_assoc, mul_div_cancel₀ _ hp]

private lemma terminal_gap {q H : ℕ} (hq : Odd q) (hH : Odd H) {k : Site}
    (hk : k ∈ cube ((q*H)/2)) : π/(q:ℝ) ≤ ‖momentum q k‖ := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  have h := (momentum_mem (hq.mul hH) hk).2.1
  rw [Nat.cast_mul, ← div_div, div_le_iff₀ hp, mul_comm] at h
  rwa [← momentum_scale q hH k, norm_smul_of_nonneg hp.le]

/-- Reserve four powers of the shell estimate for the length integral.
The remaining powers control the momentum in final units. -/
private lemma terminal_tail (F : 𝓢(ℝ,ℝ)) {s H d A : ℝ} {p : R3} {m : ℕ}
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hH : 1 ≤ H) (hd : 0 < d) (hgap : d ≤ H * ‖p‖)
    (hA : 0 < A) (hdec : ∀ r ≥ (1:ℝ), multiplier F s r p * (1+r*‖p‖)^(m+4) ≤ A * r^(2*s)) :
    (∫ r in Ioi H, multiplier F s r p / r) * ((1+H*‖p‖)^m * d^4) ≤ A * H^(2*s) := by
  have hp := zero_lt_one.trans_le hH
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let W := (1+H*‖p‖)^m * d^4
  have he : 2*s-4-1 < -1 := by linarith [hs.2]
  have hi := Integrable.const_mul (integrableOn_Ioi_rpow_of_lt he hp) (A * H^4)
  have hb : ∀ᵐ r ∂volume.restrict (Ioi H),
      ‖multiplier F s r p / r * W‖ ≤ A * H^4 * r^(2*s-4-1) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hp.trans hr
    have hn : 0 ≤ multiplier F s r p := band_nonneg hs' F r _
    have hw : W * r^4 ≤ (1+r*‖p‖)^(m+4) * H^4 := by
      unfold W
      rw [mul_assoc, ← mul_pow, pow_add, mul_assoc, ← mul_pow]
      have hd' : d*r ≤ (1+r*‖p‖)*H := by
        nlinarith [mul_le_mul_of_nonneg_right hgap hr'.le]
      gcongr
      exact le_of_lt hr
    rw [Real.norm_of_nonneg (by unfold W; positivity), div_mul_eq_mul_div,
      Real.rpow_sub_one hr'.ne', ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hr'.le
    rw [Real.rpow_sub hr', Real.rpow_ofNat, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ = multiplier F s r p * (W * r^4) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hn
      _ ≤ A * H^4 * r^(2*s) := by
        rw [← mul_assoc, mul_right_comm A]
        exact mul_le_mul_of_nonneg_right (hdec r (hH.trans (le_of_lt hr))) (by positivity)
  have hm : Measurable (fun r => multiplier F s r p) :=
    (measurable_frequency F.continuous.measurable s).comp measurable_prodMk_right
  have hf : IntegrableOn (fun r => multiplier F s r p / r * W) (Ioi H) :=
    hi.mono' ((hm.div measurable_id).mul_const W).aestronglyMeasurable hb
  rw [← integral_mul_const]
  refine (integral_mono_ae hf hi (hb.mono fun _ h => (le_abs_self _).trans h)).trans ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt he hp, sub_add_cancel,
    show 2*s-4 = -(4-2*s) by ring, neg_div_neg_eq]
  refine (mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by linarith [hs.2]))
    (by positivity : 0 ≤ A * H^4)).trans_eq ?_
  rw [show -(4-2*s) = 2*s-4 by ring, Real.rpow_sub hp, Real.rpow_ofNat]
  field_simp

theorem terminal_decay (F : 𝓢(ℝ,ℝ)) {q : ℕ} (hq : Odd q) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ H : ℕ, Odd H → ∀ k ∈ cube ((q*H)/2),
      0 ≤ terminal F s q H k ∧ terminal F s q H k * (1 + ‖momentum q k‖)^m ≤ C := by
  obtain ⟨A, hA, hdec⟩ := multiplier_decay F (m+4)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  refine ⟨(q:ℝ)⁻¹^3 * A / (π/(q:ℝ))^4, by positivity, fun s hs H hH k hk => ?_⟩
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from hH.pos)
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  constructor
  · refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun r hr => ?_)
    exact div_nonneg (band_nonneg hs' F r _) (hp.trans hr).le
  · have hzone := (momentum_mem (hq.mul hH) hk).1
    have hgap := terminal_gap hq hH hk
    rw [← momentum_scale q hH k, norm_smul_of_nonneg hp.le] at hgap ⊢
    have h := terminal_tail F (m := m) hs h1 (by positivity) hgap hA
      (fun r hr => hdec s ⟨hs.1.le, hs.2⟩ r hr _ hzone)
    rw [terminal, le_div_iff₀ (by positivity), mul_assoc, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (by positivity)).mpr
      (h.trans_eq (mul_comm _ _))) (by positivity)

private lemma terminal_weight {q : ℕ} {k : Site} (hgap : π/(q:ℝ) ≤ ‖momentum q k‖) :
    ((1+‖momentum q k‖)^6)⁻¹ ≤ ∏ i, periodWeight (π/(q:ℝ)) (k i) := by
  have he : ((1+‖momentum q k‖)^6)⁻¹ = ∏ _i : Fin 3, ((1+‖momentum q k‖)^2)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul]
  rw [he]
  refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
  have hi : |2*π/(q:ℝ) * ((k i:ℝ) + if i = 1 then 1/2 else 0)| ≤ ‖momentum q k‖ :=
    PiLp.norm_apply_le (momentum q k) i
  have hk : |π/(q:ℝ) * (k i:ℝ)| ≤ ‖momentum q k‖ := by
    have hp : 0 ≤ π/(q:ℝ) := by positivity
    rw [mul_div_assoc, abs_le] at hi
    rw [abs_le]
    split at hi <;> constructor <;> linarith only [hi.1, hi.2, hp, hgap]
  rw [periodWeight]
  apply inv_anti₀ (by positivity)
  have h := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at h
  nlinarith [norm_nonneg (momentum q k)]

theorem terminal_moments (F : 𝓢(ℝ,ℝ)) {q : ℕ} (hq : Odd q) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ H : ℕ, Odd H →
      (∑ k ∈ cube ((q*H)/2), terminal F s q H k * (1 + ‖momentum q k‖)^m) ≤ C := by
  obtain ⟨A, hA, hdec⟩ := terminal_decay F hq (m+6)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hd : 0 < π/(q:ℝ) := by positivity
  have ht := periodWeight_sum_pos hd
  refine ⟨A * (∑' j, periodWeight (π/(q:ℝ)) j)^3, by positivity, fun s hs H hH => ?_⟩
  calc
    _ ≤ ∑ k ∈ cube ((q*H)/2), A * ∏ i, periodWeight (π/(q:ℝ)) (k i) := by
      refine Finset.sum_le_sum fun k hk => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (terminal_weight (terminal_gap hq hH hk)) hA.le)
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
      exact (hdec s hs H hH k hk).2
    _ ≤ _ := by
      rw [← Finset.mul_sum, cube, Finset.sum_prod_piFinset _
        (fun (_ : Fin 3) (j : ℤ) => periodWeight (π/(q:ℝ)) j), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      apply mul_le_mul_of_nonneg_left _ hA.le
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => (periodWeight_pos _ j).le)
        ((periodWeight_summable hd).sum_le_tsum _ fun j _ => (periodWeight_pos _ j).le) 3

end ConformalQFT.Lattice.Mesh
