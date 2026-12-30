import ConformalQFT.MeshDomain
import ConformalPhi4.BMS.Change

/-! Change of the two couplings in the weighted mesh activity. On the
complex interpolation disk both couplings stay in the stability range.
The inverse radius gains one power of `d` in each norm. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Interpolation
open private BMS.Order.Interpolation.compare from ConformalPhi4.BMS.Change
set_option maxHeartbeats 1500000

private lemma weighted_entire {M L σ : ℕ} {hσ : 2 ≤ σ} {B : ℝ} (n : ℕ)
    (hM : Odd M) (hs : 4 ≤ σ) (hl : 1 ≤ L) (hB : 1 ≤ B)
    {D : Site → ℝ} (hc : Mesh.CovBound M B D) {w : Kernels} (hw : KernelBound M B w)
    (X : Finset Blk) {g m : ℂ → ℂ} (hg : Differentiable ℂ g) (hm : Differentiable ℂ m) :
    EntireJet n (fun z => Mesh.Q.weighted (hσ := hσ) (X := X) M L 1 (g z) (m z) D w) := by
  let V := fun a b => meshPotential (hσ := hσ) (X := X) M ∅ a b (D 0)
  have hv (a b : ℂ) : ContDiff ℝ n (fun φ => -V a b φ) :=
    (Mesh.potential_reg n hM hs ∅ a b (D 0)).neg.smooth
  have he : EntireJet n (fun z φ => -V (g z) (m z) φ) := by
    have H := ((EntireJet.scalar hg).mul (EntireJet.fixed (hv 1 0))).add
      ((EntireJet.scalar hm).mul (EntireJet.fixed (hv 0 1)))
    have eq (z : ℂ) (φ : BMS.Field σ hσ X) :
        g z * (-V 1 0 φ) + m z * (-V 0 1 φ) = -V (g z) (m z) φ := by
      simp only [V, meshPotential, onsite, one_mul, zero_mul, add_zero, zero_add, mul_neg,
        ← neg_add, Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_add_distrib, ← add_div]
    simp_rw [eq] at H
    exact H
  obtain ⟨q, hq⟩ := Mesh.Q.activity n hM hl 1 (trace_bound_uniform (X := X) (hσ := hσ) hs)
    hB hw hc 1
  have eq (z : ℂ) (φ : BMS.Field σ hσ X) : meshQ M L 1 (g z) D w φ = (g z)^2 * q φ := by
    rw [hq]
    unfold meshQ
    split
    · rw [one_pow, one_mul, ← mul_div_assoc]
    · rw [mul_zero]
  unfold Mesh.Q.weighted
  simp_rw [eq]
  exact ((EntireJet.scalar (hg.pow 2)).mul (EntireJet.fixed q.smooth)).mul he.exp

theorem change_uniform {B κ : ℝ} (n σ : ℕ) (hs : 4 ≤ σ) (hB : 1 ≤ B) (hk : 0 < κ) :
    ∃ c₀ > (0:ℝ), ∀ L : ℕ, 1 ≤ L → ∀ N : ℝ, 0 < N →
    ∃ C > (0:ℝ), ∃ d₀ > (0:ℝ), ∀ {M : ℕ}, Odd M → ∀ {d h t : ℝ}, d ∈ Set.Ioc (0:ℝ) d₀ →
    0 < h → d*h^4 ≤ c₀^4 → 0 < t → t ≤ L →
    ∀ (D : Site → ℝ), Mesh.CovBound M B D → ∀ w : Kernels, KernelBound M B w →
    ∀ g m g' m' : ℂ, d/2 ≤ g.re → ‖g‖ ≤ 2*d → ‖m‖ ≤ d/4 →
    ‖g'-g‖ ≤ N*d^2 → ‖m'-m‖ ≤ N*d^2 →
    changes (hσ := (by decide : 2 ≤ 4).trans hs) n L h t κ d C
      (fun X => Mesh.Q.weighted (hσ := (by decide : 2 ≤ 4).trans hs) (X := X) M L 1 g m D w)
      (fun X => Mesh.Q.weighted (hσ := (by decide : 2 ≤ 4).trans hs) (X := X) M L 1 g' m' D w) := by
  obtain ⟨c₀, hc, hq⟩ := meshQ_uniform n σ hs B κ hB hk
  refine ⟨c₀, hc, ?_⟩
  intro L hl N hN
  obtain ⟨K, hK, δ, hδ, H⟩ := hq L hl L 0 (by exact_mod_cast hl)
  let C := max K (16*N*K)
  refine ⟨C, hK.trans_le (le_max_left _ _), min (min δ 1) (1/(16*N)), by positivity, ?_⟩
  intro M hM d h t hd hh hcap ht htL D hcov w hw g m g' m' hre hg hm hgg hmm
  let hσ := (by decide : 2 ≤ 4).trans hs
  let G := fun z : ℂ => g + z*(g'-g)
  let A := fun z : ℂ => m + z*(m'-m)
  let F : ℂ → RemainderData σ hσ := fun z X => Mesh.Q.weighted M L 1 (G z) (A z) D w
  have hf (X : Finset Blk) (_ : IsPoly L 1 X) : EntireJet n (fun z => F z X) :=
    weighted_entire n hM hs hl hB hcov hw X (g := G) (m := A)
      (by unfold G; fun_prop) (by unfold A; fun_prop)
  have hp := hd.1
  obtain ⟨hdm, hdn⟩ := le_min_iff.mp hd.2
  obtain ⟨hdδ, hd₁⟩ := le_min_iff.mp hdm
  rw [le_div_iff₀ (by positivity)] at hdn
  let R := (8*N*d)⁻¹
  have hR : 1 < R :=
    (one_lt_inv₀ (by positivity : 0 < 8*N*d)).mpr (by linarith)
  have hb (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) R) :
      BMS.Order.globalFieldNorm n L 1 0 h κ (F z) ≤ ENNReal.ofReal (K*d^(1/2:ℝ)) ∧
      BMS.Order.globalZeroNorm n L 1 0 t (F z) ≤ ENNReal.ofReal (K*d^(2:ℝ)) := by
    have hcost (a : ℂ) (ha : ‖a‖ ≤ N*d^2) : ‖z*a‖ ≤ d/8 := by
      rw [norm_mul]
      refine (mul_le_mul (mem_ball_zero_iff.mp hz).le ha (norm_nonneg _)
        (zero_le_one.trans hR.le)).trans_eq ?_
      unfold R
      field_simp
    have h₁ : 3*d/4/2 ≤ (G z).re := by
      unfold G
      rw [Complex.add_re]
      linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans (hcost _ hgg))).1]
    have h₂ : ‖G z‖ ≤ 3*(3*d/4) := (norm_add_le _ _).trans (by linarith [hcost _ hgg])
    have h₃ : ‖A z‖ ≤ 3*d/4 := (norm_add_le _ _).trans (by linarith [hcost _ hmm])
    have hle : 3*d/4 ≤ d := by linarith
    have hcap' := (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ h^4)).trans hcap
    obtain ⟨ha, hb⟩ := H M hM 1 (G z) (A z) w D (3*d/4) h t (by positivity)
      (hle.trans hdδ) h₁ h₂ h₃ hw hcov hh hcap' ht htL
    refine ⟨ha.trans (ENNReal.ofReal_le_ofReal ?_), hb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (by norm_num)) hK.le
    · rw [Real.rpow_two]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) hK.le
  have hzero := hb 0 (Metric.mem_ball_self (zero_lt_one.trans hR))
  have hdiff := BMS.Order.Interpolation.compare hf hR (by positivity) (by positivity)
    (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2)
  have gain (a b : ℝ) (hab : b ≤ a+1) : (K*d^a + K*d^a)/R ≤ C*d^b := by
    calc
      _ = 16*N*K * d^(a+1) := by
        rw [Real.rpow_add hp, Real.rpow_one]
        unfold R
        field_simp
        ring
      _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_ge hp hd₁ hab)
        (by positivity) (hK.le.trans (le_max_left _ _))
  have hg₀ : G 0 = g := by simp [G]
  have hg₁ : G 1 = g' := by unfold G; ring
  have hm₀ : A 0 = m := by simp [A]
  have hm₁ : A 1 = m' := by unfold A; ring
  rw [← hg₀, ← hg₁, ← hm₀, ← hm₁]
  have bound (a : ℝ) : K*d^a ≤ C*d^a :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  exact ⟨fun X hx => (hf X hx).smooth 0, fun X hx => (hf X hx).smooth 1,
    hzero.1.trans (ENNReal.ofReal_le_ofReal (bound _)),
    hzero.2.trans (ENNReal.ofReal_le_ofReal (bound _)),
    hdiff.1.trans (ENNReal.ofReal_le_ofReal (gain _ _ (by norm_num))),
    hdiff.2.trans (ENNReal.ofReal_le_ofReal (gain _ _ (by norm_num)))⟩

end ConformalQFT.Lattice.Mesh.Contour
