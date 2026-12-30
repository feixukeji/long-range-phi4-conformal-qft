import ConformalPhi4.Limit.Functional

/-! 小集常数系数在归一化标记范数下的界。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C b : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {σ : ℕ} {hσ : 2 ≤ σ}

def price (P : Plan N) := (P.L:ℝ)^2 * (2*N.hi*(3*N.K₁^2) + N.K₁)

lemma price_small (P : Plan N) : ∀ᶠ ε in 𝓝[>] (0:ℝ), price P * ε ≤ Real.log 2 := by
  have h := (continuous_const.mul continuous_id : Continuous fun x : ℝ => price P * x)
  exact eventually_nhdsWithin_of_eventually_nhds
    ((h.tendsto 0).eventually_le_const (by simpa using Real.log_pos one_lt_two))

lemma potential_origin (X : Finset Blk) (g m : ℂ) (c : ℝ) :
    potential Set.univ g m c (0 : BMS.Field σ hσ X) =
      (X.card:ℂ) * (g * (3 * (c:ℂ)^2) - m * c) := by
  have h (x : X) :
      (∫ y in Set.univ ∩ cb x.val,
        let t := fieldTrace (0 : BMS.Field σ hσ X) x (zeroIndex 2) y
        g * (wick4 c t : ℂ) + m * (wick2 c t : ℂ)) = g * (3 * (c:ℂ)^2) - m*c := by
    rw [Set.univ_inter]
    have he : (∫ _ in cb x.val, g * (3 * (c:ℂ)^2) - m*c) = g * (3 * (c:ℂ)^2) - m*c :=
      integral_const _ |>.trans (by simp)
    refine Eq.trans ?_ he
    refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
    have hz : fieldTrace (0 : BMS.Field σ hσ X) x (zeroIndex 2) y = 0 := by
      have h := trace_restrictSmooth (hσ := hσ) 0 x (zeroIndex 2) (cb_sub_cube hy)
      rw [map_zero,map_zero] at h
      exact h
    simp [hz,wick2,wick4]; ring
  simp only [potential,h,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]

lemma Cp_bound (A : D.Dynamics P ε) : |(A.J.D.Cp : E3 → ℝ) 0| ≤ N.K₁ := by
  have hC : |(A.J.D.Cp : E3 → ℝ) 0| ≤ N.K₁ := by
    have h := (A.J.D.shortDistance 0 (mem_mi.mpr (by simp)) 0
      (by simp [euclideanLength])).2
    rw [pa_zero] at h
    exact h
  exact hC

lemma price_bound (hc : A.Critical g μ) (he : P.A * ε ≤ 1) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ (P.L:ℝ)^2) (hb : 0 ≤ b) (hb' : b ≤ (P.L:ℝ)^2)
    {c : ℝ} (hC : |c| ≤ N.K₁) (X : Finset Blk) :
    ‖potential Set.univ ((a:ℂ) * (A.input g μ n).g) ((b:ℂ) * (A.input g μ n).m)
      c (0 : BMS.Field A.S.rg.σ A.S.rg.hσ X)‖ ≤ X.card * (price P * ε) := by
  let u := A.input g μ n
  have hε := A.S.small.range.1
  have hn := N.hi_pos
  have hk := N.kp
  have hg : ‖u.g‖ ≤ 2*N.hi*ε := by
    have h := (hc.couplings he n).1
    have he' := norm_add_le (u.g - (D.center P.L ε : ℂ)) (D.center P.L ε : ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg A.S.pos.le] at he'
    change ‖u.g - (D.center P.L ε : ℂ)‖ ≤ D.center P.L ε / 2 at h
    linarith [A.S.estimates.2.1,A.S.pos]
  have hm : ‖u.m‖ ≤ ε := by
    change ‖((A.path g μ n).2.1 : ℂ)‖ ≤ ε
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (hc.2.2.1 n).trans (by rw [Real.rpow_two,sq,← mul_assoc]; exact mul_le_of_le_one_left hε.le A.S.small.m)
  rw [potential_origin,norm_mul,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Nat.cast_nonneg _)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  rw [show ‖(3:ℂ)‖ = (3:ℝ) by norm_num]
  refine le_trans (b := ((P.L:ℝ)^2 * (2*N.hi*ε)) * (3*N.K₁^2) +
    ((P.L:ℝ)^2 * ε) * N.K₁) ?_ (by unfold price; exact le_of_eq (by ring))
  change a * ‖u.g‖ * _ + b * ‖u.m‖ * _ ≤ _
  gcongr

def amplitude (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (w : Data A) :=
  ∑ X ∈ (kids P.L {origin 1}).powerset.filter
    (fun X => X.card ≤ 8 ∧ cover P.L X = {origin 1}), coefficient A g μ n w X

lemma amplitude_real (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) {w : Data A} (hw : RealMark A w) :
    conj (amplitude A g μ n w) = amplitude A g μ n w := by
  have h : RealInput P.L 0 (A.input g μ n) := A.S.rg.real_input _
  simp [amplitude,coefficient,← integral_conj,hw _,← Complex.exp_conj,
    potential_conj (Complex.conj_eq_iff_im.mpr h.1) (Complex.conj_eq_iff_im.mpr h.2.1)]

lemma coef_bound (hc : A.Critical g μ) (he : P.A * ε ≤ 1) (hp : price P * ε ≤ Real.log 2)
    (n : ℕ) (w : Center A) (X : Finset Blk) (hx : Layer X) :
    ‖coefficient A g μ n w.val X‖ ≤ (4:ℝ)^X.card * localSize w X := by
  have h := one_le_pow₀ (n := 2) P.L1.le
  have ht : |ctAt P.L ε A.J.D.cov| ≤ N.K₁ := by
    rw [ctAt,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      P.L1.le (by linarith [dim_lower A]))).trans (Cp_bound A)
  have hv := price_bound hc he n zero_le_one h zero_le_one h ht X
  rw [Complex.ofReal_one,one_mul,one_mul] at hv
  unfold coefficient
  rw [norm_mul,Complex.norm_exp]
  have hv' := (Complex.re_le_norm _).trans (hv.trans
    (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg X.card)))
  have eq : Real.exp (X.card * Real.log 2) = 2^X.card := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  refine (mul_le_mul (local_average w X hx) ((Real.exp_le_exp.mpr hv').trans_eq eq)
    (Real.exp_pos _).le (mul_nonneg ENNReal.toReal_nonneg (by positivity))).trans_eq ?_
  rw [mul_assoc,← mul_pow]
  ring_nf

theorem amplitude_bound (hc : A.Critical g μ) (he : P.A * ε ≤ 1) (hp : price P * ε ≤ Real.log 2)
    (n : ℕ) (w : Center A) : ‖amplitude A g μ n w.val‖ ≤ 4 * normH w := by
  have hl : 4 ≤ base P := (by norm_num : (4:ℝ) ≤ 65536^5).trans
    (pow_le_pow_left₀ (by norm_num) P.large _)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun X hx =>
    coef_bound hc he hp n w X ?_)).trans (center_sum w (by norm_num) hl _))
  exact fun y hy => kids_level P.odd (i := 0) (center_poly P 1).2 y
    (mem_powerset.mp (mem_filter.mp hx).1 hy)

end
end ConformalPhi4.Limit
