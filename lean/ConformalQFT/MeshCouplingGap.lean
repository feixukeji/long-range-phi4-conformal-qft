import ConformalQFT.MeshDomain
import ConformalQFT.MeshRadii

/-! The couplings after one mesh step differ from the bare rescaling
by order `d²`, uniformly in the mesh level and in the exponent. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped SchwartzMap Real FourierTransform ENNReal

attribute [local irreducible] BMS.Order.Readout.count

/-- Pass the finite absolute-sum estimates to the signed mesh integral. -/
private lemma integral_bound {F : ℝ → ℝ} {s D : ℝ} {L k j : ℕ}
    (h : ∀ E : Finset Site, (spacing L (k+1))^3 * (∑ z ∈ E, |added F s L k j z|) ≤ D) :
    |localIntegral F s L k j| ≤ D := by
  let f := fun z => (spacing L (k+1))^3 * added F s L k j z
  have hw : 0 ≤ (spacing L (k+1))^3 := by unfold spacing; positivity
  have hb (E : Finset Site) : ∑ z ∈ E, ‖f z‖ ≤ D := by
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, ← Finset.mul_sum]
    exact h E
  have hf := summable_of_sum_le (fun z => norm_nonneg (f z)) hb
  have he : localIntegral F s L k j = ∑' z, f z := by
    unfold localIntegral f spacing
    rw [tsum_mul_left, Nat.cast_pow, div_eq_inv_mul, inv_pow]
  rw [he, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (f := f) hf).trans (hf.tsum_le_of_sum_le hb)

private lemma scaled_estimates {L : ℕ} {ε A d : ℝ} {g m : ℂ}
    (hl : 1 ≤ L) (he : ε ∈ Ioc (0:ℝ) 1) (hle : (L:ℝ)^ε ≤ 4/3) (hd : 0 < d)
    (hm : (L:ℝ)^2 * (4*A*d^(2-1/6:ℝ)) ≤ d) (hgm : InCouplingRange A d (1/6) g m) :
    let g' := scalePower L (scalingDimension ε) 4 * g
    let m' := scalePower L (scalingDimension ε) 2 * m
    ‖g‖ ≤ 3*d ∧ ‖m‖ ≤ d ∧ d/2 ≤ g'.re ∧ ‖g'‖ ≤ 2*d ∧ ‖m'‖ ≤ d/4 := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hmass : (L:ℝ)^2 * (A*d^(2-1/6:ℝ)) ≤ d/4 := by linarith only [hm]
  obtain ⟨_,hg,hm₀,hre,_⟩ := BMS.Order.local_couplings hl he (by linarith only [hle]) hd
    (hmass.trans (by linarith only [hd])) hgm
  simp only [scalePower, Nat.cast_ofNat, BMS.Order.StepReg.scale_four,
    show 3-2*scalingDimension ε = (3+ε)/2 by unfold scalingDimension; ring]
  refine ⟨hg,hm₀,hre,?_,?_⟩
  · have h := norm_sub_norm_le g (d:ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hd.le] at h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith only [h,hgm.1,mul_le_mul_of_nonneg_right hle (norm_nonneg g)]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hL
      (by linarith only [he.2] : (3+ε)/2 ≤ 2)).trans_eq (Real.rpow_two _))
      hgm.2 (norm_nonneg _) (sq_nonneg _)).trans hmass

/-- The Wick correction in the mass uses the quartic probe and the
covariance at the new level. -/
private lemma deviation {g m α₄ α₂ : ℂ} {p q c D J U d : ℝ}
    (hp : |p| ≤ D) (hq : |q| ≤ D) (hc : |c| ≤ J) (hg : ‖g‖ ≤ 2*d)
    (h₄ : ‖α₄‖ ≤ U*d^2) (h₂ : ‖α₂‖ ≤ U*d^2) :
    ‖g - (p:ℂ)*g^2 - α₄ - g‖ ≤ (4*D + U + 6*J*U)*d^2 ∧
    ‖m - (q:ℂ)*g^2 - α₂ - 6*(c:ℂ)*α₄ - m‖ ≤ (4*D + U + 6*J*U)*d^2 := by
  have hD := (abs_nonneg _).trans hp
  have hJ := (abs_nonneg _).trans hc
  have hterm {x : ℝ} (hx : |x| ≤ D) : ‖-(x:ℂ)*g^2‖ ≤ 4*D*d^2 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact (mul_le_mul hx (pow_le_pow_left₀ (norm_nonneg _) hg 2) (sq_nonneg _) hD).trans_eq
      (by ring)
  have hwick : ‖6*(c:ℂ)*α₄‖ ≤ 6*J*(U*d^2) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) h₄ (norm_nonneg _) (by positivity)
  rw [show g - (p:ℂ)*g^2 - α₄ - g = -(p:ℂ)*g^2 - α₄ by ring,
    show m - (q:ℂ)*g^2 - α₂ - 6*(c:ℂ)*α₄ - m = -(q:ℂ)*g^2 - α₂ - 6*(c:ℂ)*α₄ by ring]
  constructor
  · refine (norm_sub_le ..).trans ((add_le_add (hterm hp) h₄).trans ?_)
    linarith only [(norm_nonneg _).trans hwick]
  · exact (norm_sub_le ..).trans ((add_le_add
      ((norm_sub_le ..).trans (add_le_add (hterm hq) h₂)) hwick).trans_eq (by ring))

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {n σ : ℕ} {hσ : 2 ≤ σ} {A : ℝ}

include hr hB hF in
theorem coupling_gap (hn' : 9 ≤ n) (hσ' : 4 ≤ σ) (hu : σ ≤ 10) (hA : 0 < A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ, ∀ cmin > (0:ℝ), ∀ L : ℕ, ∀ ho : Odd L, 3 ≤ L →
    ∃ N > (0:ℝ), ∃ d₀ > (0:ℝ), ∀ {ε d c η : ℝ}, cmin ≤ c →
      ∀ he : ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 4/3 → d ∈ Ioc 0 d₀ → η ≤ 3/16 →
    ∀ (k : ℕ) (u : Input σ hσ), InBox n L k A κ ε c d η u →
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let g := scalePower L (scalingDimension ε) 4 * u.g
    let m := scalePower L (scalingDimension ε) 2 * u.m
    let u' := meshStep F (power ε) ho k μ u
    d/2 ≤ g.re ∧ ‖g‖ ≤ 2*d ∧ ‖m‖ ≤ d/4 ∧ ‖u'.g-g‖ ≤ N*d^2 ∧ ‖u'.m-m‖ ≤ N*d^2 := by
  obtain ⟨κ₀,hκ₀,hread⟩ := probe_bound hs hr hB hF hn n σ hn' hσ' hu
  obtain ⟨J,hJ,_,hcov⟩ := cov_control hB hF hn A
  have hj := zero_lt_one.trans_le hJ
  obtain ⟨D,hD,hint⟩ := added_integrals hB hF hn
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hk κ' hk' cmin hmin L ho hl
  obtain ⟨K₀,hK₀,hprobe⟩ := hread κ hk κ' hk'
  obtain ⟨d₀,hd₀,hsmall⟩ := choose_threshold hn' ho.pos (A := 4*A) (J := J) hmin
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hL₂ : 2 ≤ (L:ℝ) := by exact_mod_cast (show 2 ≤ L by omega)
  have hLp := zero_lt_one.trans_le hL
  let P := max (36 * (D * Real.log L)) (48 * (D * (L:ℝ)^(3/2:ℝ)))
  have hP : 0 < P := lt_of_lt_of_le (by positivity) (le_max_right ..)
  let T := BMS.Order.Readout.allowance J K₀ A
  have hT : 0 < T := BMS.Order.Readout.allowance_pos hj hK₀ hA
  let U := BMS.Order.Readout.count * T
  have hU : 0 ≤ U := mul_nonneg BMS.Order.Readout.count_nonneg hT.le
  refine ⟨4*P + U + 6*J*U, by positivity, d₀, hd₀, ?_⟩
  intro ε d c η hc he hle hd hη k u hbox μ g m u'
  obtain ⟨hd₁,hcap,hmass,hratio,_⟩ := hsmall d hd ε he c hc
  have he' : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1, by linarith only [he.2]⟩
  obtain ⟨hg₀,hm₀,hre,hg,hm⟩ := scaled_estimates ho.pos he' hle hd.1 hmass hbox.1
  refine ⟨hre,hg,hm,?_⟩
  have hcov' : |cov F ε L (k+1) 0| ≤ J := (hcov ho.pos he (k+1) 0).1
  have hct : |ct F ε L k| ≤ J := by
    have hΔ : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith only [he.2]
    rw [ct, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr (by positivity)))).trans hcov'
  have ht : d*(referenceRadius L ε)^4 ≤ 1 := by
    obtain ⟨ht,ht'⟩ := BMS.Order.reference_bounds ho.pos he'
    obtain ⟨hc₀,hc₁⟩ := BMS.Order.Stability.cap_bounds n J
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 4) hd.1.le).trans
      (hcap.trans (pow_le_one₀ hc₀.le hc₁))
  let a := probes u μ (ct F ε L k)
  have hcoef := hprobe ho.pos he k hj hct hA (hmin.trans_le hc) hd.1 ht hratio u hg₀ hm₀
    hbox.2.2.2.1 hbox.2.2.2.2.1 hbox.2.2.2.2.2
  obtain ⟨h₄,h₂,_⟩ := alpha_bounds ho.pos he.1 hd.1 hT (a := a) (η := η) hcoef
  have drop (p : ℝ) (hp : p ≤ 0) :
      BMS.Order.Readout.count * (T * (L:ℝ)^p * d^(11/4-η)) ≤ U*d^2 := by
    unfold U
    rw [mul_assoc BMS.Order.Readout.count T]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_of_le_one_right hT.le (Real.rpow_le_one_of_one_le_of_nonpos hL hp))
      ((Real.rpow_le_rpow_of_exponent_ge hd.1 hd₁
        (by linarith only [hη] : (2:ℝ) ≤ 11/4-η)).trans_eq (Real.rpow_two _))
      (Real.rpow_nonneg hd.1.le _) hT.le) BMS.Order.Readout.count_nonneg
  have hi := hint _ (power_interval he) L hL₂ k
  have ha₂ : |a₂ F (power ε) L k| ≤ P := by
    rw [a₂, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 36)]
    exact (mul_le_mul_of_nonneg_left (integral_bound (fun E => (hi E).1))
      (by norm_num : (0:ℝ) ≤ 36)).trans (le_max_left ..)
  have ha₃ : |a₃ F (power ε) L k| ≤ P := by
    rw [a₃, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 48)]
    exact (mul_le_mul_of_nonneg_left (integral_bound (fun E => (hi E).2.1))
      (by norm_num : (0:ℝ) ≤ 48)).trans (le_max_right ..)
  simp only [u', meshStep, meshCouplings, dimension]
  exact deviation (m := m) ha₂ ha₃ hcov' hg
    (h₄.trans (drop (-8) (by norm_num))) (h₂.trans (drop (-5) (by norm_num)))

end ConformalQFT.Lattice.Mesh.Contour
