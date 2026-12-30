import ConformalQFT.MeshStep
import ConformalPhi4.BMS.ContoursQuadratic

/-! The translated mesh quadratic activity. Its sixth power can be
absorbed at either endpoint using the mesh quartic and the continuous
gradient regulator. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Interpolation
  BMS.Order.Extract
open scoped ENNReal ContDiff
open private quartic_nonneg from ConformalQFT.MeshPointwise

variable {M n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {g m : ℂ} {A B d b b' s h t Z κ K : ℝ}

noncomputable def sixth (σ : ℕ) (hσ : 2 ≤ σ) (K κ : ℝ) : Prop :=
  ∀ {M L : ℕ}, Odd M → 0 < L → ∀ {X : Finset Blk}, IsPoly L 0 X → X.card ≤ 2 →
    ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ φ : BMS.Field σ hσ X,
      max 1 (s * directionNorm σ hσ X φ) ^ 6 ≤ K * Real.exp (s^4 * quartic M ∅ φ / 8) * largeReg κ φ

theorem sixth_exists (hs : 4 ≤ σ) (hk : 0 < κ) :
    ∃ K > (0:ℝ), sixth σ ((by decide : 2 ≤ 4).trans hs) K κ := by
  obtain ⟨C, hC, h⟩ := Mesh.pointwise_field_bound 6 σ hs κ (1/8) hk (by norm_num)
  refine ⟨C+1, by positivity, ?_⟩
  intro M L hM hl X hp hx s hsp hs₁ φ
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM.pos
  have hv : (1/2:ℝ) ≤ remaining M ∅ X := by
    rw [remaining_eq hM hp.2, Finset.sdiff_empty, region_card hM hp.2,
      Nat.cast_mul, Nat.cast_pow, mul_div_cancel_right₀ _ (by positivity)]
    exact le_trans (by norm_num : (1/2:ℝ) ≤ 1) (by exact_mod_cast Finset.card_pos.mpr hp.1.1)
  have hq := quartic_nonneg M ∅ φ
  have he : 1 ≤ Real.exp (s^4 * quartic M ∅ φ / 8) := Real.one_le_exp (by positivity)
  have hr := large_one hk φ
  rcases le_total 1 (s * directionNorm σ _ X φ) with hu | hu
  · rw [max_eq_right hu, mul_pow]
    have hb := h hl hp (hx.trans (by decide)) hM ∅ hv (s^4)
      ⟨by positivity, pow_le_one₀ hsp.le hs₁⟩ φ 6 le_rfl
    have hpow : (s^4) ^ (-(↑(6:ℕ):ℝ)/4) = (s^6)⁻¹ := by
      rw [← Real.rpow_natCast_mul hsp.le,
        show (↑(4:ℕ):ℝ)*(-↑(6:ℕ)/4) = -↑(6:ℕ) by norm_num,
        Real.rpow_neg hsp.le, Real.rpow_natCast]
    rw [hpow, show 1/8*s^4*quartic M ∅ φ = s^4 * quartic M ∅ φ / 8 by ring] at hb
    refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hsp.le 6)).trans ?_
    rw [← mul_assoc, ← mul_assoc, mul_left_comm (s^6), mul_inv_cancel₀ (by positivity), mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le) (zero_le_one.trans hr)
  · rw [max_eq_left hu, one_pow]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hC.le) he) hr

noncomputable def shiftFee (n : ℕ) (B K : ℝ) := (((n:ℝ)+1) * Mesh.Q.price n B * 9 * 2^6 * K)

lemma shiftFee_pos (n : ℕ) (hB : 1 ≤ B) (hK : 0 < K) : 0 < shiftFee n B K := by
  have := Mesh.Q.price_pos n hB
  unfold shiftFee
  positivity

set_option maxHeartbeats 1500000 in
theorem shifted_q (hM : Odd M) (hs : 4 ≤ σ) (W : Width n B d s h t) (G : Couplings B A d b b' g m)
    (hl : 0 < L) (hp : IsPoly L 0 X) (hx : X.card ≤ 2)
    (H : sixth σ hσ K κ) {w : Kernels} (hw : KernelBound M B w)
    {D : Site → ℝ} (hc : Mesh.CovBound M B D)
    (ζ φ ξ : BMS.Field σ hσ X) (hZ : 1 ≤ Z) (hz : directionNorm σ hσ X ζ ≤ Z) (hsh : s*h ≤ Z)
    (hξ : ξ = ζ+φ ∨ ξ = φ) :
    Bound n h φ (fun ψ => meshQ M L 0 g D w (ζ+ψ))
      (shiftFee n B K * t^2 * Z^6 * Real.exp (s^4*quartic M ∅ ξ/8) * largeReg κ ξ) := by
  let q := directionNorm σ hσ X
  let U := max 1 (s * q ξ)
  let R := 2*Z*U/s
  have hsp := W.sp
  have hzp := zero_lt_one.trans_le hZ
  have hu : 1 ≤ U := le_max_left ..
  have hup := zero_lt_one.trans_le hu
  have h₁ : Z ≤ Z*U := le_mul_of_one_le_right hzp.le hu
  have h₂ : U ≤ Z*U := le_mul_of_one_le_left hup.le hZ
  have hR : 1 ≤ R := (le_div_iff₀ hsp).mpr (by linarith [W.one])
  have hh : h ≤ R := (le_div_iff₀ hsp).mpr (by linarith)
  have hφ : q (ζ+φ) ≤ R := by
    have h₃ : s*q ξ ≤ U := le_max_right ..
    unfold R
    rw [le_div_iff₀' hsp]
    rcases hξ with hξ | hξ
    · rw [← hξ]
      linarith
    · have hv := mul_le_mul_of_nonneg_left (map_add_le_add q ζ φ) hsp.le
      have hsζ := (mul_le_of_le_one_left (apply_nonneg q ζ) W.one).trans hz
      rw [hξ] at h₃
      linarith
  have hq := to_bound W.hp (Mesh.Q.local_jets n hM hl hp hx (trace_bound_uniform hs)
    W.big hw hc (ζ+φ) g hR hh hφ)
  have hshift : Bound n h φ (fun ψ => meshQ M L 0 g D w (ζ+ψ))
      (((n:ℝ)+1) * (Mesh.Q.price n B * ‖g‖^2 * R^6)) := by
    refine ⟨hq.nn, hq.smooth.comp (contDiff_const.add contDiff_id), ?_⟩
    simpa only [BMS.Order.fieldJet, iteratedFDeriv_comp_add_left] using hq.jet
  refine hshift.mono ?_
  have hpr := Mesh.Q.price_pos n W.big
  have hd := W.dp
  calc
    _ ≤ ((n:ℝ)+1) * (Mesh.Q.price n B * (3*d)^2 * R^6) := by gcongr; exact G.gnorm
    _ = ((n:ℝ)+1) * Mesh.Q.price n B * 9 * 2^6 * (d/s^3)^2 * Z^6 * U^6 := by
      unfold R
      field_simp
      ring
    _ ≤ ((n:ℝ)+1) * Mesh.Q.price n B * 9 * 2^6 * t^2 * Z^6 *
        (K * Real.exp (s^4*quartic M ∅ ξ/8) * largeReg κ ξ) := by
      exact mul_le_mul (by gcongr; exact W.rel) (H hM hl hp hx s hsp W.one ξ)
        (by positivity) (by positivity)
    _ = _ := by unfold shiftFee; ring

end ConformalQFT.Lattice.Mesh.Contour
