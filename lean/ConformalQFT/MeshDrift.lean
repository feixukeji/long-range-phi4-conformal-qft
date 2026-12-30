import ConformalQFT.MeshCouplingGap
import ConformalQFT.MeshAdvance
import ConformalPhi4.BMSBudget

/-! The quartic coupling follows the limiting quadratic drift up to the
quartic probe and the mesh error in the second coefficient. The mass
keeps its order-two estimate under relabeling. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped SchwartzMap Real FourierTransform ENNReal

attribute [local irreducible] BMS.Order.Readout.count
set_option maxHeartbeats 1500000

private lemma drift_error {F : ℝ → ℝ} {L k : ℕ} {ε d D U : ℝ} {g α : ℂ}
    (hl : 1 ≤ L) (hg : ‖scalePower L (scalingDimension ε) 4 * g‖ ≤ 2*d)
    (hcoef : |a₂ F (power ε) L k - coefficient F L ε| ≤ D * spacing L k)
    (hα : ‖α‖ ≤ U*d^rB) :
    let gL := scalePower L (scalingDimension ε) 4 * g
    ‖gL - (a₂ F (power ε) L k:ℂ)*gL^2 - α -
      ((↑((L:ℝ)^ε):ℂ)*g - (drift F L ε:ℂ)*g^2)‖ ≤ U*d^rB + 4*D*(d^2*spacing L k) := by
  intro gL
  have hscale : (↑((L:ℝ)^ε):ℂ)*g = gL := by
    simp only [gL, scalePower, Nat.cast_ofNat, BMS.Order.StepReg.scale_four]
  have hD : (drift F L ε:ℂ)*g^2 = (coefficient F L ε:ℂ)*gL^2 := by
    rw [drift, two_mul, Real.rpow_add (by exact_mod_cast hl : 0 < (L:ℝ)), ← hscale]
    push_cast
    ring
  rw [hscale, hD, show gL - (a₂ F (power ε) L k:ℂ)*gL^2 - α -
    (gL - (coefficient F L ε:ℂ)*gL^2) =
    -α - (↑(a₂ F (power ε) L k - coefficient F L ε):ℂ)*gL^2 by rw [Complex.ofReal_sub]; ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact add_le_add hα ((mul_le_mul hcoef (pow_le_pow_left₀ (norm_nonneg _) hg 2)
    (sq_nonneg _) ((abs_nonneg _).trans hcoef)).trans_eq (by ring))

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {n σ : ℕ} {hσ : 2 ≤ σ} {A : ℝ}

include hr hB hF in
theorem drift_gap (hn' : 9 ≤ n) (hσ' : 4 ≤ σ) (hu : σ ≤ 10) (hA : 0 < A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ cmin > (0:ℝ), ∀ L : ℕ, ∀ ho : Odd L, 3 ≤ L →
    ∃ N > (0:ℝ), ∃ d₀ > (0:ℝ), ∀ {ε d c : ℝ}, cmin ≤ c →
      ∀ he : ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 4/3 → d ∈ Ioc 0 d₀ →
    ∀ (k : ℕ) (u : Input σ hσ), InBox n L k A κ ε c d ηB u →
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let u' := advance F (power ε) ho k μ u
    ‖u'.g - ((↑((L:ℝ)^ε):ℂ)*u.g - (drift F L ε:ℂ)*u.g^2)‖ ≤ N * (d^rB + d^2*spacing L k) ∧
    ‖u'.m - (↑((L:ℝ)^((3+ε)/2)):ℂ)*u.m‖ ≤ N*d^2 := by
  obtain ⟨κ₁, hκ₁, hgap⟩ := coupling_gap (hσ := hσ) hs hr hB hF hn hn' hσ' hu hA
  obtain ⟨κ₂, hκ₂, hread⟩ := probe_bound hs hr hB hF hn n σ hn' hσ' hu
  obtain ⟨J, hJ, _, hcov⟩ := cov_control hB hF hn A
  have hj := zero_lt_one.trans_le hJ
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro κ hk cmin hmin L ho hl
  obtain ⟨hk₁, hk₂⟩ := le_min_iff.mp hk.2
  have hself : κ ∈ Ioc 0 κ := ⟨hk.1, le_rfl⟩
  obtain ⟨M, hM, d₁, hd₁, H⟩ := hgap κ ⟨hk.1, hk₁⟩ κ hself cmin hmin L ho hl
  obtain ⟨K₀, hK₀, hprobe⟩ := hread κ ⟨hk.1, hk₂⟩ κ hself
  obtain ⟨D, _, hsum⟩ := coefficient_sum hB hF hn (show 1 < L by omega)
  obtain ⟨d₂, hd₂, hsmall⟩ := BMS.Order.readout_threshold n L cmin A
  let T := BMS.Order.Readout.allowance J K₀ A
  have hT : 0 < T := BMS.Order.Readout.allowance_pos hj hK₀ hA
  let U := BMS.Order.Readout.count * (T * (L:ℝ)^(-8:ℝ))
  let N := max M (max U (4*D))
  have hN : M ≤ N := le_max_left ..
  refine ⟨N, hM.trans_le hN, min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro ε d c hc he hle hd k u hbox μ u'
  obtain ⟨hdg, hdr⟩ := le_min_iff.mp hd.2
  obtain ⟨_, hg, _, _, hm⟩ := H hc he hle ⟨hd.1, hdg⟩ (by norm_num [ηB]) k u hbox
  constructor
  · obtain ⟨hd', href, hq, hmass⟩ := hsmall d ⟨hd.1, hdr⟩
    have he' : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1, he.2.trans (by norm_num)⟩
    obtain ⟨_, hg₀, hm₀, _⟩ := BMS.Order.local_couplings ho.pos he' (by linarith only [hle])
      hd.1 hmass hbox.1
    obtain ⟨ht₀, htL⟩ := BMS.Order.reference_bounds ho.pos he'
    have ht := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le htL 4) hd.1.le).trans href
    have hratio := BMS.Order.Readout.ratio hn' ho.pos he' hmin hc ⟨hd.1, hd'⟩ hq
    have hct : |ct F ε L k| ≤ J := by
      have hΔ : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith only [he.2]
      rw [ct, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ho.pos)
          (neg_nonpos.mpr (by positivity)))).trans (hcov ho.pos he (k+1) 0).1
    let a := probes u μ (ct F ε L k)
    have hcoef := hprobe ho.pos he k hj hct hA (hmin.trans_le hc) hd.1 ht hratio u hg₀ hm₀
      hbox.2.2.2.1 hbox.2.2.2.2.1 hbox.2.2.2.2.2
    have hα : ‖scalePower L (scalingDimension ε) 4 * ∑ X ∈ sm L FSp.Δ₀, a X 0‖ ≤ U*d^rB := by
      unfold U
      rw [mul_assoc BMS.Order.Readout.count]
      exact (alpha_bounds ho.pos he.1 hd.1 hT (a := a) (η := ηB) hcoef).1
    simp only [u', advance, meshStep, meshCouplings, dimension]
    refine (drift_error ho.pos hg ((hsum ε he).1 k) hα).trans ?_
    rw [mul_add N]
    exact add_le_add
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hd.1.le _))
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (by unfold spacing; positivity))
  · have hscale : scalePower L (scalingDimension ε) 2 = (↑((L:ℝ)^((3+ε)/2)):ℂ) := by
      simp only [scalePower, Nat.cast_ofNat,
        show 3-2*scalingDimension ε = (3+ε)/2 by unfold scalingDimension; ring]
    rw [hscale] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hN (sq_nonneg _))

end ConformalQFT.Lattice.Mesh.Contour
