import ConformalQFT.BridgePositiveTail
import ConformalQFT.ShellExtension

/-! The tail comparison is uniform in the exponent and the reference
amplitude. Changing variables on each nonzero frequency ray converts it
to order of the two spectral densities. -/
namespace ConformalQFT.Lattice.Shell.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4
open scoped Real SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option Elab.async false

variable {F : 𝓢(ℝ,ℝ)} {s a r L lo hi : ℝ}

private lemma upper (hs : s ∈ Icc (3/4:ℝ) (4/5)) (ha : 0 ≤ a) (ha' : a ≤ hi)
    {x : ℝ} (hx : 1 ≤ x) (hb : x^(-(2/5:ℝ)) * hi^2 ≤ 1/2) :
    ray s (square F a) x ≤ 1/2 * (x * F x^2) := by
  have hp := zero_lt_one.trans_le hx
  have he : x^(2*s-1) ≤ x * x^(-(2/5:ℝ)) := by
    refine (Real.rpow_le_rpow_of_exponent_le hx
      (by linarith [hs.2] : 2*s-1 ≤ 1 + -(2/5:ℝ))).trans_eq ?_
    rw [Real.rpow_add hp,Real.rpow_one]
  have he' := mul_le_mul he (pow_le_pow_left₀ ha ha' 2) (sq_nonneg _) (by positivity)
  rw [mul_assoc] at he'
  rw [ray,square,mul_pow,← mul_assoc,mul_left_comm (1/2:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he'.trans (mul_le_mul_of_nonneg_left hb hp.le)) (sq_nonneg _)

private lemma far (hs : s ∈ Icc (3/4:ℝ) (4/5)) (ha : 0 ≤ a) (ha' : a ≤ hi)
    (hn : (∫ x in Ioi (0:ℝ), x * F x^2) = 1)
    (hg : (∫ x in Ioi (0:ℝ), ray s (square F a) x) = 1) (hr : 0 < r) (hl : 5 ≤ L)
    (hb : ∀ x ≥ L*r, 1 ≤ x ∧ x^(-(2/5:ℝ)) * hi^2 ≤ 1/2) :
    (∫ x in Ioi (L*r), ray s (square F a) x) ≤ ∫ x in Ioi r, ray s (profile F s) x := by
  have h₀ : 0 ≤ 5*r := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hl hr.le
  have hij : Ioi (L*r) ⊆ Ioi 0 := Ioi_subset_Ioi (h₀.trans h₁)
  have hf : IntegrableOn (fun x => x * F x^2) (Ioi 0) :=
    Integrable.of_integral_ne_zero (hn.trans_ne one_ne_zero)
  have hk : IntegrableOn (ray s (square F a)) (Ioi 0) :=
    Integrable.of_integral_ne_zero (hg.trans_ne one_ne_zero)
  refine le_trans ?_ (tail_lower hs hn hr)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show tail F (L*r) ≤ tail F (5*r) from ?_)
    (by norm_num : (0:ℝ) ≤ 1/2))
  · rw [tail,← integral_const_mul]
    refine setIntegral_mono_on (hk.mono_set hij) ((hf.mono_set hij).const_mul _)
      measurableSet_Ioi fun x hx => ?_
    exact upper hs ha ha' (hb x (le_of_lt hx)).1 (hb x (le_of_lt hx)).2
  exact setIntegral_mono_set (hf.mono_set (Ioi_subset_Ioi h₀))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx =>
      mul_nonneg (h₀.trans (le_of_lt hx)) (sq_nonneg _))
    (ae_of_all _ fun _ hx => h₁.trans_lt hx)

theorem tail_order (h₀ : 0 < F 0) (hn : (∫ x in Ioi (0:ℝ), x * F x^2) = 1)
    (hlo : 0 < lo) (hi : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ a ∈ Icc lo hi,
      (∫ x in Ioi (0:ℝ), ray s (square F a) x) = 1 → ∀ r > (0:ℝ),
      (∫ x in Ioi ((N:ℝ)*r), ray s (square F a) x) ≤ ∫ x in Ioi r, ray s (profile F s) x := by
  obtain ⟨A,_,d,hd,hnear⟩ := near h₀ hn hlo
  have ht : Tendsto (fun x : ℝ => x^(-(2/5:ℝ))*hi^2) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/5)).mul_const (hi^2)
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))))
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually (eventually_ge_atTop A),hN.eventually (eventually_ge_atTop 5),
    (hN.atTop_mul_const hd).eventually (eventually_ge_atTop R)] with N hA hL hR' s hs a ha hg r hr
  rcases le_total r d with h|h
  · exact hnear _ hA s hs a ha.1 hg r ⟨hr,h⟩
  exact far hs (hlo.le.trans ha.1) ha.2 hn hg hr hL fun x hx =>
    hR x (hR'.trans ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans hx))

def radialBand (w : ℝ → ℝ) : Bands := fun _ p => w ‖p‖

private lemma ray_change (s : ℝ) (w : ℝ → ℝ) {p : R3} (hp : p ≠ 0) (hL : 0 ≤ L) :
    (∫ x in Ioi (L*‖p‖), ray s w x) =
      (‖p‖ * ‖p‖^(2*s-1)) * mixture s (radialBand w) (Ioi L) p := by
  have hp' := norm_pos_iff.mpr hp
  rw [← integral_comp_mul_right_Ioi' (ray s w) L hp',smul_eq_mul,mixture,
    ← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have h := hL.trans (le_of_lt hx)
  rw [ray,Real.mul_rpow h hp'.le,dilation,radialBand,norm_smul_of_nonneg h]
  ring

lemma spectral_order (hL : 1 ≤ L)
    (h : ∀ r > (0:ℝ), (∫ x in Ioi (L*r), ray s (square F a) x) ≤
      ∫ x in Ioi r, ray s (profile F s) x) (p : R3) (hp : p ≠ 0) :
    mixture s (radialBand (square F a)) (Ioi L) p ≤ mixture s (target F s) (Ioi 1) p := by
  have hh := h ‖p‖ (norm_pos_iff.mpr hp)
  have he := ray_change s (profile F s) hp zero_le_one
  rw [one_mul] at he
  rw [ray_change s _ hp (zero_le_one.trans hL),he] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

end
end ConformalQFT.Lattice.Shell.Bridge
