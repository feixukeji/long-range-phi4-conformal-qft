import ConformalPhi4.Volume.RoutePair

/-! Identification of the product of the periodic source gains with
the variance of the complete unperiodized band, for large periods. -/
open MeasureTheory ProbabilityTheory Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical

def quadratic (j : E3 → ℝ) (C : E3 → ℝ) := ∫ x, j x * ∫ y, j y * C (x-y)

lemma push_source {l : ℝ} (hl : 0 < l) (Δ : ℝ) (j F : E3 → ℝ) :
    (∫ x, nextSource l Δ j x * F x) = l^(-Δ) * ∫ x, j x * F (l⁻¹ • x) := by
  let f := fun x => j x * F (l⁻¹ • x)
  have he (x) : nextSource l Δ j x * F x = l^(3-Δ) * f (l • x) := by
    rw [nextSource,mul_assoc]; unfold f; rw [inv_smul_smul₀ hl.ne']
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul volume f l,
    show Module.finrank ℝ E3 = 3 by simp,abs_of_pos (by positivity),smul_eq_mul,
    Real.rpow_sub hl,Real.rpow_neg hl.le,Real.rpow_ofNat]
  unfold f; field_simp

lemma quadratic_push {l : ℝ} (hl : 0 < l) (Δ : ℝ) (j C : E3 → ℝ) :
    quadratic (nextSource l Δ j) C = quadratic j (fun x => (l^(-Δ))^2 * C (l⁻¹ • x)) := by
  unfold quadratic
  rw [push_source hl Δ j (fun x => ∫ y, nextSource l Δ j y * C (x-y))]
  conv_lhs =>
    enter [2,2,x,2]
    rw [push_source hl Δ j (fun y => C (l⁻¹ • x-y))]
  simp only [smul_sub,mul_left_comm (j _) (l^(-Δ)),mul_left_comm (j _) ((l^(-Δ))^2),
    integral_const_mul]
  rw [sq,mul_assoc]

lemma quadratic_add {j F G : E3 → ℝ} (hj : Ward1.BC j) (hF : Continuous F) (hG : Continuous G)
    {b c : ℝ} (hb : ∀ x, |F x| ≤ b) (hc : ∀ x, |G x| ≤ c) :
    quadratic j (F+G) = quadratic j F + quadratic j G := by
  have hi {f : E3 → ℝ} (h : Continuous f) (x : E3) :
      Integrable (fun y => j y * f (x-y)) :=
    (hj.mul_cont (h.comp (continuous_const.sub continuous_id))).integrable
  have ht {f : E3 → ℝ} {b : ℝ} (h : Continuous f) (h' : ∀ x, |f x| ≤ b) :
      Integrable (fun x => j x * ∫ y, j y * f (x-y)) := by
    apply Ward1.BC.integrable
    apply hj.mul_cont
    refine continuous_of_dominated (bound := fun y => |j y| * b) (fun x => (hi h x).aestronglyMeasurable)
      (fun x => ae_of_all _ fun y => ?_) (hj.integrable.abs.mul_const _) (ae_of_all _ fun y => ?_)
    · rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_left (h' _) (abs_nonneg _)
    exact continuous_const.mul (h.comp (continuous_id.sub continuous_const))
  have he (x : E3) : (∫ y, j y * (F+G) (x-y)) =
      (∫ y, j y * F (x-y)) + ∫ y, j y * G (x-y) := by
    simp only [Pi.add_apply,mul_add]
    exact integral_add (hi hF x) (hi hG x)
  unfold quadratic
  simp_rw [he,mul_add]
  exact integral_add (ht hF hb) (ht hG hc)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε : ℝ} {j : E3 → ℝ}

def band (_A : D.Dynamics P ε) (k : ℕ) (x : E3) :=
  D.P (scalingDimension ε) ((P.L:ℝ)^k)⁻¹ 1 (euclid x)

lemma band_bound (A : D.Dynamics P ε) (k : ℕ) :
    Continuous (band A k) ∧ ∀ x, |band A k x| ≤ D.supD [] := by
  have hd : 1 ≤ 2 * scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have h₀ : 0 ≤ ((P.L:ℝ)^k)⁻¹ := by positivity
  have h₁ := inv_le_one_of_one_le₀ (one_le_pow₀ P.L1.le (n := k))
  have he : band A k = (D.shellIntegral hd h₀ : E3 → ℝ) :=
    funext fun x => (D.shell_value hd h₀ h₁ x).symm
  rw [he]
  exact ⟨sm_cont _,fun x => by simpa only [pw_nil] using D.shell_bound hd h₀ h₁ [] x⟩

lemma quadratic_step (A : D.Dynamics P ε) (k : ℕ) (hj : Ward1.BC j) :
    quadratic j (band A (k+1)) = quadratic j (band A 1) +
      quadratic (nextSource P.L (scalingDimension ε) j) (band A k) := by
  have hd : 1 ≤ 2 * scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  let c := ((P.L:ℝ)^(-scalingDimension ε))^2
  let F := fun x : E3 => c * band A k ((P.L:ℝ)⁻¹ • x)
  have he : band A (k+1) = F + band A 1 := by
    funext x
    rw [Nat.add_comm k 1]
    unfold F c band
    rw [split_kernel P.odd.pos hd,pow_one,Pi.add_apply,map_smul]
  have hv := band_bound A k
  obtain ⟨hu,hh⟩ := band_bound A 1
  have hc : Continuous F := continuous_const.mul (hv.1.comp (show Continuous (fun x : E3 => (P.L:ℝ)⁻¹ • x) by fun_prop))
  have hb (x) : |F x| ≤ |c| * D.supD [] := by
    unfold F; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv.2 _) (abs_nonneg _)
  rw [he,quadratic_add hj hc hu hb hh,add_comm,quadratic_push (zero_lt_one.trans P.L1)]

theorem gain_eventually (A : D.Dynamics P ε) (k : ℕ) (hj : Ward1.BC j) :
    ∀ᶠ q in atTop, gainAll A q k j = Complex.exp ((quadratic j (band A k):ℂ)/2) := by
  induction k generalizing j with
  | zero =>
    exact Eventually.of_forall fun q => by simp [gainAll,band,quadratic,DCutoff.P,Cov141.PU]
  | succ k ih =>
    obtain ⟨r,hr⟩ := chart_eventually P.odd.pos k hj
    filter_upwards [hr,ih (nextSource_BC (zero_lt_one.trans P.L1) _ hj)] with q hq he
    have hs : 3 ≤ sideAt P.L q k := (show 3 ≤ q+3 by omega).trans (sideAt_ge P.odd.pos _ _)
    rw [← sideAt_eq] at hq
    have hv := periodic_variance A hs (lawAt_spec A _) hq.1 hj hq.2
    have hb : Var[smearSource j;lawAt A (sideAt P.L q k)] = quadratic j (band A 1) := by
      unfold quadratic band
      rw [pow_one]; exact hv
    rw [gainAll,he,gain,hb,← Complex.exp_add,quadratic_step A k hj,Complex.ofReal_add,add_div]

end
end ConformalPhi4.Volume
