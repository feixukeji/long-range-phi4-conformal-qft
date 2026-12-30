import ConformalQFT.TwistEndData
import ConformalQFT.MeshMixed

/-! Covariance of the terminal jets. The derivative acts on the actual
interpolated plane wave at momentum `momentum q k`. -/
namespace ConformalQFT.Lattice.Mesh.End
open MeasureTheory Set ConformalPhi4 Flow Flow.FC Tiling BMS Classical
open scoped SchwartzMap ComplexConjugate
open private harmonic_pair from ConformalQFT.MeshCov
open private apply_bound from ConformalQFT.MeshMixed
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200

variable {q H : ℕ} {K : 𝓢(ℝ,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))

lemma last_shift (F : ℝ → ℝ) (s : ℝ) (hq : Odd q) (hH : Odd H) (z w : Site) :
    lastCov F s q H (z+(q*H) • w) = (-1:ℝ)^(w 1) * lastCov F s q H z := by
  rw [lastCov,lastCov,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Grid.character_re,character_shift (hq.mul hH),← Grid.character_re,
    show (-1:ℂ)^(w 1) = ↑((-1:ℝ)^(w 1)) by push_cast; rfl,
    Complex.re_ofReal_mul,mul_left_comm]

lemma covariance (F : 𝓢(ℝ,ℝ)) {s : ℝ} (he : s ∈ Ioc (3/4:ℝ) (4/5))
    (hq : Odd q) (hH : Odd H) (a : MultiIndex) (x y : E3) :
    (∫ φ, (pa a φ : E3 → ℝ) x * (pa a φ : E3 → ℝ) y ∂law hs F s hq hH) =
      partialCov K (H:ℝ)⁻¹ (lastCov F s q H) a a x y :=
  partial_covariance hs (signed_gaussian (hq.mul hH) _) (signed_cov (hq.mul hH)
    (lastCov_pos F he hq hH) (last_shift F s hq hH)) _ _ _ _ _

def modeJet (K : 𝓢(ℝ,ℝ)) (q H : ℕ) (a : MultiIndex) (x : E3) (k : Site) :=
  iteratedFDeriv ℝ (wd a).length (wave K (H:ℝ)⁻¹ (momentum q k)) (DCutoff.euclid x) (axes a)

include hs in
lemma mode_identity (F : ℝ → ℝ) (s : ℝ) (q : ℕ) (hH : Odd H) (a : MultiIndex) (x y : E3) :
    partialCov K (H:ℝ)⁻¹ (lastCov F s q H) a a x y =
      ∑ k ∈ Lattice.cube ((q*H)/2), Mesh.terminal F s q H k *
        (modeJet K q H a x k * conj (modeJet K q H a y k)).re := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  let d := (H:ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hp
  obtain ⟨E,hx⟩ := coeff_local hs d (DCutoff.euclid x)
  obtain ⟨D,hy⟩ := coeff_local hs d (DCutoff.euclid y)
  let U := partialWeight K d a x
  let V := partialWeight K d a y
  have h (k) : (modeJet K q H a x k * conj (modeJet K q H a y k)).re =
      ∑ z ∈ E, ∑ w ∈ D, U z * V w * harmonic (z-w) (momentum (q*H) k) := by
    have he : momentum q k = d⁻¹ • momentum (q*H) k := by
      rw [show d⁻¹ = H from inv_inv _,momentum_scale q hH]
    unfold modeJet
    rw [he,iteratedFDeriv_wave_sum hs hd hx,iteratedFDeriv_wave_sum hs hd hy,
      map_sum,Finset.sum_mul_sum]
    simp only [Complex.re_sum,harmonic_pair]
    rfl
  rw [partialCov,mixed_liftCov_sum hx hy]
  simp_rw [h,lastCov,Finset.mul_sum]
  rw [Finset.sum_comm (s := Lattice.cube ((q*H)/2))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm (s := Lattice.cube ((q*H)/2))]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

include hs hr in
theorem uniform_covariance (F : 𝓢(ℝ,ℝ)) (hq : Odd q) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ H : ℕ, Odd H → ∀ a ∈ mi 6, ∀ x y,
      |partialCov K (H:ℝ)⁻¹ (lastCov F s q H) a a x y| ≤ C := by
  obtain ⟨A,hA,hw⟩ := wave_bounds hs hr
  obtain ⟨B,hB,hb⟩ := terminal_moments F hq 12
  obtain ⟨_,_,hn⟩ := terminal_decay F hq 0
  refine ⟨A^2*B,by positivity,fun s he H hH a ha x y => ?_⟩
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  have hm : (wd a).length ≤ 6 := by rw [wd_len]; exact mem_mi.mp ha
  have hu (k : Site) (z : E3) :
      ‖modeJet K q H a z k‖ ≤ A * (1+‖momentum q k‖)^6 := by
    refine (apply_bound (fun i => (axes_norm a i).le)
      ((hw _ (inv_pos.mpr hp) (momentum q k)).2 _ (hm.trans (by decide)) (DCutoff.euclid z)).1).trans ?_
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
      (le_add_of_nonneg_left zero_le_one) _).trans (pow_le_pow_right₀
        (le_add_of_nonneg_right (norm_nonneg _)) hm)) hA.le
  rw [mode_identity hs F s q hH]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hb s he H hH) (sq_nonneg A)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [abs_mul,abs_of_nonneg (hn s he H hH k hk).1,mul_left_comm (A^2)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (hn s he H hH k hk).1
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_mul (hu k x) (hu k y) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end
end ConformalQFT.Lattice.Mesh.End
