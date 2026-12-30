import ConformalPhi4.Volume.Chart

/-! Gaussian smearings before the tilt. The estimate holds for every q, even
if the support of the source meets several copies of the fundamental cell. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS.FluctuationLaw

-- The finite-sample argument of WardSourceLaw does not use the BMS bounds.
private theorem limit_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {X : Ω → ℝ} {B : ℝ}
    (hm : ∀ n, Measurable (Y n)) (hg : ∀ n, HasGaussianLaw (Y n) μ)
    (hz : ∀ n, ∫ ω, Y n ω ∂μ = 0) (hv : ∀ n, Var[Y n;μ] ≤ B)
    (ht : ∀ ω, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))) :
    HasGaussianLaw X μ ∧ (∫ ω, X ω ∂μ = 0) ∧ Var[X;μ] ≤ B := by
  have hmX : Measurable X := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ht)
  have := Measure.isProbabilityMeasure_map (μ := μ) hmX.aemeasurable
  obtain ⟨v,hv',k,hk,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => Var[Y n;μ]) (fun n => ⟨variance_nonneg _ _,hv n⟩)
  have he : μ.map X = gaussianReal 0 v.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    let z := fun x : ℝ => Complex.exp ((t:ℂ) * x * Complex.I)
    have hc : Continuous z := by unfold z; fun_prop
    have hbound (x : ℝ) : ‖z x‖ ≤ 1 := by
      unfold z
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    have hdt : Tendsto (fun n => ∫ ω, z (Y (k n) ω) ∂μ) atTop (𝓝 (∫ ω, z (X ω) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
        (fun n => (hc.measurable.comp (hm (k n))).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ fun ω => hbound _)
        (ae_of_all _ fun ω => (hc.tendsto _).comp ((ht ω).comp hk.tendsto_atTop))
    let F := fun u : ℝ => charFun (gaussianReal 0 u.toNNReal) t
    have hf : Continuous F := by
      unfold F
      simp_rw [charFun_gaussianReal]
      fun_prop
    have eq (n) : F (Var[Y (k n);μ]) = ∫ ω, z (Y (k n) ω) ∂μ := by
      have h := (hg (k n)).map_eq_gaussianReal
      rw [hz] at h
      unfold F
      rw [← h,charFun_apply_real,integral_map (hm _).aemeasurable (by fun_prop)]
    rw [charFun_apply_real,integral_map hmX.aemeasurable (by fun_prop)]
    exact tendsto_nhds_unique hdt (((hf.tendsto v).comp hlim).congr eq)
  refine ⟨⟨by rw [he]; infer_instance⟩,?_,?_⟩
  · have he' : ∫ x, x ∂(μ.map X) = 0 := by rw [he,integral_id_gaussianReal]
    rwa [integral_map hmX.aemeasurable (by fun_prop)] at he'
  · rw [← variance_id_map hmX.aemeasurable,he,variance_id_gaussianReal,Real.coe_toNNReal _ hv'.1]
    exact hv'.2

variable {D : DCutoff} {Δ : ℝ} {L M q : ℕ} {γ : Measure Sm} {j : E3 → ℝ}

lemma as_shell (h : D.Gaussian Δ L M q γ) : ShellLaw D Δ (q+3) (L^M) γ := by
  simpa only [ShellLaw,DCutoff.Gaussian,DCutoff.side,Nat.add_sub_cancel,pow_one,Nat.cast_pow] using h

theorem diagonal (hL : 1 ≤ L) (h : D.Gaussian Δ L M q γ) (x : E3) :
    (∫ φ, ((φ : E3 → ℝ) x)^2 ∂γ) = D.P Δ ((L:ℝ)^M)⁻¹ 1 0 := by
  let y := DCutoff.euclid x
  let u := nearest (((↑(L^M):ℝ))⁻¹ • y)
  have hp : (0:ℝ) < ↑(L^M) := by exact_mod_cast pow_pos (show 0 < L from hL) M
  have hy : InBox (L^M) u y := by
    intro i
    have h₀ := nearest_bound (((↑(L^M):ℝ))⁻¹ • y) i
    have he : y i = (↑(L^M):ℝ) * ((((↑(L^M):ℝ))⁻¹ • y : R3) i) :=
      (mul_inv_cancel_left₀ hp.ne' (y i)).symm
    rw [he,← mul_sub,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left h₀ hp.le).trans_eq (by ring)
  have hh := shell_local (by omega : 3 ≤ q+3) (one_le_pow₀ hL) (as_shell h) hy hy
    (fun i => by rw [sub_self,abs_zero]; omega)
  rw [sub_self,Nat.cast_pow] at hh
  simp only [pow_two]
  exact hh

theorem smear_gaussian (hL : 1 ≤ L) (h : D.Gaussian Δ L M q γ) (hj : Ward1.BC j) :
    HasGaussianLaw (smearSource j) γ ∧ (∫ ζ, smearSource j ζ ∂γ = 0) ∧
      Var[smearSource j;γ] ≤ D.P Δ ((L:ℝ)^M)⁻¹ 1 0 * (mass j)^2 := by
  have := h.1
  let c := D.P Δ ((L:ℝ)^M)⁻¹ 1 0
  have hc : 0 ≤ c := by unfold c; rw [← diagonal hL h 0]; exact integral_nonneg fun _ => sq_nonneg _
  have hg : IsGaussianProcess (fun (x : E3) (ζ : Sm) => (ζ : E3 → ℝ) x) γ :=
    h.2.1.comp_right DCutoff.euclid
  have hz (x : E3) : ∫ ζ, (ζ : E3 → ℝ) x ∂γ = 0 := h.2.2.1 (DCutoff.euclid x)
  have hi (x : E3) := (hg.hasGaussianLaw_eval x).memLp_two
  have hb (x y : E3) : |∫ ζ, (ζ : E3 → ℝ) x * (ζ : E3 → ℝ) y ∂γ| ≤ c := by
    refine abs_integral_le_integral_abs.trans ?_
    refine le_trans (b := ∫ ζ, (((ζ : E3 → ℝ) x)^2 + ((ζ : E3 → ℝ) y)^2)/2 ∂γ) ?_ ?_
    · refine integral_mono ((hi x).integrable_mul (hi y)).abs
        (((hi x).integrable_sq.add (hi y).integrable_sq).div_const _) fun ζ => ?_
      dsimp only
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((ζ : E3 → ℝ) x + (ζ : E3 → ℝ) y),
        sq_nonneg ((ζ : E3 → ℝ) x - (ζ : E3 → ℝ) y)]
    · erw [integral_div,integral_add (hi x).integrable_sq (hi y).integrable_sq,
        diagonal hL h,diagonal hL h]; unfold c; exact le_of_eq (by ring)
  obtain ⟨S,w,hw,ht⟩ := exists_samples hj
  have hs (n) : HasGaussianLaw (sample (S n) (w n)) γ := (hg.smul (w n)).hasGaussianLaw_fun_sum
  have h₀ (n) : ∫ ζ, sample (S n) (w n) ζ ∂γ = 0 := by
    unfold sample
    rw [integral_finsetSum _ (fun x _ => (hg.hasGaussianLaw_eval x).integrable.const_mul _)]
    exact sum_eq_zero fun x _ => by rw [integral_const_mul,hz,mul_zero]
  refine limit_gaussian (Y := fun n => sample (S n) (w n))
    (fun n => Finset.measurable_sum _ fun _ _ => (ev_meas_at _).const_mul _) hs h₀ ?_ ht
  intro n
  refine le_trans (b := c * (∑ x ∈ S n, |w n x|)^2) ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (hw n) _) hc)
  have hm (x y : E3) : Integrable (fun ζ : Sm =>
      w n x * (ζ : E3 → ℝ) x * (w n y * (ζ : E3 → ℝ) y)) γ :=
    ((hi x).const_mul _).integrable_mul ((hi y).const_mul _)
  rw [variance_eq_integral (hs n).aemeasurable,h₀]
  simp only [sub_zero,sample,pow_two,sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hm x y)]
  refine sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hm x y)]
  refine sum_le_sum fun y _ => ?_
  simp_rw [mul_mul_mul_comm (w n x) _ (w n y),integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)

theorem smear_exp (hL : 1 ≤ L) (h : D.Gaussian Δ L M q γ) (hj : Ward1.BC j) :
    Integrable (fun ζ => Real.exp (smearSource j ζ)) γ ∧
    (∫ ζ, Real.exp (smearSource j ζ) ∂γ) ≤
      Real.exp (D.P Δ ((L:ℝ)^M)⁻¹ 1 0 * (mass j)^2 / 2) := by
  have := h.1
  obtain ⟨hs,hz,hv⟩ := smear_gaussian hL h hj
  obtain ⟨hi,he⟩ := Source.factor_mean hs hz 1
  have hu (ζ) : Real.exp (smearSource j ζ) =
      Real.exp (Var[smearSource j;γ]/2) * Source.factor γ (smearSource j) 1 ζ := by
    rw [Source.factor,← Real.exp_add]; congr 1; ring
  simp_rw [hu]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,he,mul_one,Real.exp_le_exp]
  exact div_le_div_of_nonneg_right hv (by norm_num)

end
end ConformalPhi4.Volume
