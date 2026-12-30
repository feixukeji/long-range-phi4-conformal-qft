import ConformalPhi4.BMS.AnalyticInput
import ConformalPhi4.BMS.Combination
import ConformalPhi4.BMS.Coefficients

/-! 最后一次改变耦合。沿连接两种局部势的直线使用半径与 d⁻¹ 成比例
的圆盘，对两个范数各获得一个 d。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical QEstimate
open private PotentialEstimate.minus_potential PotentialEstimate.piece_formula
  from ConformalPhi4.BMS.Potential
open private potential_add from ConformalPhi4.BMSPotentialUpdate
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {B C R h t κ : ℝ}

private lemma compare {F : ℂ → RemainderData σ hσ}
    (hf : ∀ X, IsPoly L 1 X → EntireJet n (fun z => F z X))
    (hR : 1 < R) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hh : ∀ z ∈ Metric.ball (0:ℂ) R, globalFieldNorm n L 1 0 h κ (F z) ≤ ENNReal.ofReal B)
    (ht : ∀ z ∈ Metric.ball (0:ℂ) R, globalZeroNorm n L 1 0 t (F z) ≤ ENNReal.ofReal C) :
    globalFieldNorm n L 1 0 h κ (F 0 - F 1) ≤ ENNReal.ofReal ((B+B)/R) ∧
    globalZeroNorm n L 1 0 t (F 0 - F 1) ≤ ENNReal.ofReal ((C+C)/R) := by
  let D := fun z => F 0 - F z
  have he (X) (hx : IsPoly L 1 X) : EntireJet n (fun z => D z X) :=
    (EntireJet.fixed ((hf X hx).smooth 0)).sub (hf X hx)
  have hv (X) (hx : IsPoly L 1 X) (φ) (j) (hj : j ≤ n) (v) :
      Vanish 0 (fun z => iteratedFDeriv ℝ j (D z X) φ v) := by
    have H := ((he X hx).diff j hj φ v 0).hasDerivAt.isBigO_sub
    have hz : D 0 X = (fun _ => 0) := by funext x; simp [D]
    have hJ : iteratedFDeriv ℝ j (D 0 X) φ v = 0 := by
      rw [hz]
      cases j with
      | zero => rw [iteratedFDeriv_zero_apply]
      | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
    simpa only [Vanish,hJ,sub_zero,zero_add,pow_one] using H
  have hs z : Smooth n L (F z) := fun X hx => (hf X hx).smooth z
  have hz := Metric.mem_ball_self (x := (0:ℂ)) (zero_lt_one.trans hR)
  have h₁ (z) (hz' : z ∈ Metric.ball (0:ℂ) R) :
      globalFieldNorm n L 1 0 h κ (D z) ≤ ENNReal.ofReal (B+B) :=
    (normAt_sub false (hs 0) (hs z)).trans
      ((add_le_add (hh 0 hz) (hh z hz')).trans_eq (ENNReal.ofReal_add hb hb).symm)
  have h₂ (z) (h : z ∈ Metric.ball (0:ℂ) R) :
      globalZeroNorm n L 1 0 t (D z) ≤ ENNReal.ofReal (C+C) :=
    (normAt_sub true (κ := κ) (hs 0) (hs z)).trans
      ((add_le_add (ht 0 hz) (ht z h)).trans_eq (ENNReal.ofReal_add hc hc).symm)
  have a := (Vanish.polymer L 1 0 (fun X hx =>
    Vanish.field_probe (he X hx) (hv X hx) h κ R)).trans
      (Vanish.bound hR (add_nonneg hb hb) h₁)
  have b := (Vanish.polymer L 1 0 (fun X hx =>
    Vanish.jet_probe (he X hx) (hv X hx) 0 t R)).trans
      (Vanish.bound hR (add_nonneg hc hc) h₂)
  rw [pow_one] at a b
  exact ⟨a,b⟩

lemma entire_weight (n : ℕ) (hs : 4 ≤ σ) (hl : 0 < L)
    (hw : 1 ≤ B) {D : Sm} (hc : CovBound B D) (he : EvenCov D)
    {w : WeightedKernels} (hw' : w.kernelNorm ≤ B) (X : Finset Blk)
    {g m : ℂ → ℂ} (hg : Differentiable ℂ g) (hm : Differentiable ℂ m) :
    EntireJet n (fun z => weighted (X := X) (hσ := hσ) L 1 (g z) (m z) D w) := by
  let b := (D:E3 → ℝ) 0
  let V := fun a c => potential (X := X) (hσ := hσ) Set.univ a c b
  have hv (a c) : ContDiff ℝ n (fun φ => -V a c φ) := by
    unfold V
    rw [PotentialEstimate.minus_potential]
    exact ContDiff.sum fun x _ =>
      (PotentialEstimate.piece_formula (trace_bound_uniform hs) MeasurableSet.univ a c b x n).1
  have mulV (z a c : ℂ) (φ : Field σ hσ X) : z*V a c φ = V (z*a) (z*c) φ := by
    simp only [V,potential,mul_sum,← integral_const_mul]
    exact sum_congr rfl fun _ _ => integral_congr_ae (ae_of_all _ fun _ => by dsimp; ring)
  have hv' : EntireJet n (fun z φ => -V (g z) (m z) φ) := by
    have H := ((EntireJet.scalar hg).mul (EntireJet.fixed (hv 1 0))).add
      ((EntireJet.scalar hm).mul (EntireJet.fixed (hv 0 1)))
    have eq (z) (φ : Field σ hσ X) :
        g z * (-V 1 0 φ) + m z * (-V 0 1 φ) = -V (g z) (m z) φ := by
      rw [mul_neg,mul_neg,← neg_add,mulV,mulV]
      unfold V
      rw [potential_add]
      simp
    simp_rw [eq] at H
    exact H
  obtain ⟨Q,hQ⟩ := localQ_activity n σ hs (i := 1) (X := X) hl 1 hw hw' hc he
  have eq (z) (φ : Field σ hσ X) : localQ L 1 (g z) D w φ = (g z)^2 * Q φ := by
    rw [hQ]
    simp only [localQ,one_pow,one_mul]
    split <;> simp
  unfold weighted
  simp_rw [eq]
  exact ((EntireJet.scalar (hg.pow 2)).mul (EntireJet.fixed Q.smooth)).mul hv'.exp

theorem kernel_size {K₁ Kᵥ A ε : ℝ} (hl : Odd L) (he : 0 < ε)
    {D : CovarianceData K₁ σ L ε} {v w : WeightedKernels}
    (hw : w.kernelNorm ≤ A) (hv : CovarianceKernels L ε D.cov v)
    (H : ∃ k, CovarianceKernels L ε D.cov k ∧ k.kernelNorm ≤ Kᵥ) :
    (v + w.dilate L (scalingDimension ε) (by exact_mod_cast hl.pos)).kernelNorm ≤ Kᵥ + A := by
  obtain ⟨k,hk,hb⟩ := H
  have eq : v = k := by
    refine weighted_ext (funext fun i => Lp.ext ?_)
    filter_upwards [v.weight_rep i,k.weight_rep i,hv i,hk i] with x h₁ h₂ h₃ h₄
    rw [← h₁,← h₂,h₃,h₄]
  subst k
  have h : 1 ≤ (L:ℝ) := by exact_mod_cast hl.pos
  have hn : 0 ≤ w.kernelNorm := (norm_nonneg _).trans (w.norm_data_le 0)
  have hm := (WeightedKernels.dilate_kernelNorm_le he.le h w).trans
    ((mul_le_of_le_one_left hn
      (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num))).trans hw)
  refine ciSup_le fun i => ?_
  exact (norm_add_le _ _).trans (add_le_add ((v.norm_data_le i).trans hb)
    (((w.dilate L (scalingDimension ε) h).norm_data_le i).trans hm))

def changes (n L : ℕ) (h t κ d C : ℝ) (Q T : RemainderData σ hσ) : Prop :=
  Smooth n L Q ∧ Smooth n L T ∧
  globalFieldNorm n L 1 0 h κ Q ≤ ENNReal.ofReal (C*d^(1/2:ℝ)) ∧
  globalZeroNorm n L 1 0 t Q ≤ ENNReal.ofReal (C*d^(2:ℝ)) ∧
  globalFieldNorm n L 1 0 h κ (Q-T) ≤ ENNReal.ofReal (C*d^(3/4:ℝ)) ∧
  globalZeroNorm n L 1 0 t (Q-T) ≤ ENNReal.ofReal (C*d^(11/4:ℝ))

theorem change_uniform (n σ : ℕ) (hs : 4 ≤ σ) (hB : 1 ≤ B) (hk : 0 < κ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ L : ℕ, 1 ≤ L → ∀ N : ℝ, 0 < N →
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ {d h t : ℝ}, d ∈ Set.Ioc (0:ℝ) d₀ →
    0 < h → d*h^4 ≤ c₀^4 → 0 < t → t ≤ L →
    ∀ (D : Sm), CovBound B D → EvenCov D → ∀ w : WeightedKernels, w.kernelNorm ≤ B →
    ∀ g m g' m' : ℂ, d/2 ≤ g.re → ‖g‖ ≤ 2*d → ‖m‖ ≤ d/4 →
    ‖g'-g‖ ≤ N*d^2 → ‖m'-m‖ ≤ N*d^2 →
    changes (hσ := (by decide : 2 ≤ 4).trans hs) n L h t κ d C
      (fun X => weighted (hσ := (by decide : 2 ≤ 4).trans hs) (X := X) L 1 g m D w)
      (fun X => weighted (hσ := (by decide : 2 ≤ 4).trans hs) (X := X) L 1 g' m' D w) := by
  obtain ⟨c₀,hc,hq⟩ := localQ_uniform n σ hs B κ hB hk
  refine ⟨c₀,hc,?_⟩
  intro L hl N hN
  have hl' : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  obtain ⟨C,hC,D₀,hD,H⟩ := hq L hl L 0 hl'
  let M := max C (16*N*C)
  refine ⟨M,hC.trans_le (le_max_left _ _),min (min D₀ 1) (1/(16*N)),by positivity,?_⟩
  intro d h t hd hh hhc ht ht' D hcov he w hw g m g' m' hg hgm hm hgg hmm
  let hσ := (by decide : 2 ≤ 4).trans hs
  let G := fun z : ℂ => g + z*(g'-g)
  let A := fun z : ℂ => m + z*(m'-m)
  let F : ℂ → RemainderData σ hσ := fun z X => weighted L 1 (G z) (A z) D w
  have hf (X) (_ : IsPoly L 1 X) : EntireJet n (fun z => F z X) :=
    entire_weight n hs hl hB hcov he hw X (g := G) (m := A) (by unfold G; fun_prop)
      (by unfold A; fun_prop)
  have hp := hd.1
  obtain ⟨hdm,hdn⟩ := le_min_iff.mp hd.2
  obtain ⟨hdD,hd₁⟩ := le_min_iff.mp hdm
  rw [le_div_iff₀ (by positivity)] at hdn
  let R := (8*N*d)⁻¹
  have hR : 1 < R := (one_lt_inv₀ (by positivity : 0 < 8*N*d)).mpr (by linarith)
  have hb (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) R) :
      globalFieldNorm n L 1 0 h κ (F z) ≤ ENNReal.ofReal (C*d^(1/2:ℝ)) ∧
      globalZeroNorm n L 1 0 t (F z) ≤ ENNReal.ofReal (C*d^(2:ℝ)) := by
    have hcost (a : ℂ) (ha : ‖a‖ ≤ N*d^2) : ‖z*a‖ ≤ d/8 := by
      rw [norm_mul]
      refine (mul_le_mul (mem_ball_zero_iff.mp hz).le ha (norm_nonneg _) (by linarith)).trans_eq ?_
      unfold R
      field_simp
    have h₁ : 3*d/4/2 ≤ (G z).re := by
      unfold G
      rw [Complex.add_re]
      linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans (hcost _ hgg))).1]
    have h₂ : ‖G z‖ ≤ 3*(3*d/4) :=
      (norm_add_le _ _).trans (by linarith [hcost _ hgg])
    have h₃ : ‖A z‖ ≤ 3*d/4 :=
      (norm_add_le _ _).trans (by linarith [hcost _ hmm])
    have hcap : 3*d/4*h^4 ≤ c₀^4 :=
      (mul_le_mul_of_nonneg_right (by linarith : 3*d/4 ≤ d) (by positivity)).trans hhc
    obtain ⟨ha,hb⟩ := H 1 (G z) (A z) w D (3*d/4) h t (by positivity)
      (by linarith) h₁ h₂ h₃ hw hcov he hh hcap ht ht'
    refine ⟨ha.trans (ENNReal.ofReal_le_ofReal ?_), hb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by linarith) (by norm_num)) hC.le
    · rw [Real.rpow_two]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le
  have H₀ := hb 0 (Metric.mem_ball_self (zero_lt_one.trans hR))
  have H₁ := compare hf hR (by positivity) (by positivity) (fun z hz => (hb z hz).1)
    (fun z hz => (hb z hz).2)
  have chg (a b : ℝ) (hab : b ≤ a+1) :
      (C*d^a+C*d^a)/R ≤ M*d^b := by
    calc
      _ = 16*N*C * d^(a+1) := by
        rw [Real.rpow_add hp,Real.rpow_one]
        unfold R
        field_simp
        ring
      _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_ge hp hd₁ hab)
        (by positivity) (hC.le.trans (le_max_left _ _))
  have h0 : G 0 = g := by simp [G]
  have h1 : G 1 = g' := by unfold G; ring
  have hm0 : A 0 = m := by simp [A]
  have hm1 : A 1 = m' := by unfold A; ring
  rw [← h0,← h1,← hm0,← hm1]
  refine ⟨fun X hx => (hf X hx).smooth 0,fun X hx => (hf X hx).smooth 1,
    H₀.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))),
    H₀.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))),
    H₁.1.trans (ENNReal.ofReal_le_ofReal (chg _ _ (by norm_num))),
    H₁.2.trans (ENNReal.ofReal_le_ofReal (chg _ _ (by norm_num)))⟩

end
end ConformalPhi4.BMS.Order.Interpolation
