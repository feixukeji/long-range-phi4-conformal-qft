import ConformalPhi4.UV.Bulk.Potential

/-! 部分抽取指数中出现的所有数值参数，先统一到相同的误差 d。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {b d : ℝ}

abbrev sec (O : Orbit P ε) (I : O.S.rg.Shell) :=
  covarianceSection P.L (scalingDimension ε) I.D.cov

lemma sec_gap (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) (hk : k ≠ 0)
    (p : ℕ) (W : Finset Blk) (x : E3) :
    |sec O (O.J k) p W x - sec O J p W x| ≤
      8 * vpCost P.L (scalingDimension ε) (N.U * (1+N.W)) p * O.S.rg.decay k := by
  let f := fun (I : O.S.rg.Shell) y => covariancePower P.L (scalingDimension ε) I.D.cov p (x-y)
  let F := fun y => f (O.J k) y - f J y
  let A := {y | (x,y) ∈ tX W}
  have hi (I : O.S.rg.Shell) : Integrable (f I) :=
    (integrable_comp_sub_left _ x).2 (covariancePower_integrable I.D P.odd.pos p)
  have hv : volume (Metric.closedBall x 1) = ENNReal.ofReal 8 := by
    rw [Real.volume_pi_closedBall _ zero_le_one]; norm_num
  have he (y : E3) (hy : y ∉ Metric.closedBall x 1) : ‖F y‖ = 0 := by
    have hx : 1 ≤ ‖x-y‖ := by
      rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,not_le] at hy; exact hy.le
    unfold F f
    erw [covariancePower_zero_of_norm (O.J k).D P.odd.pos p hx,
      covariancePower_zero_of_norm J.D P.odd.pos p hx,sub_zero,norm_zero]
  change |(∫ y in A, f (O.J k) y) - ∫ y in A, f J y| ≤ _
  rw [← integral_sub (hi _).integrableOn (hi _).integrableOn,← Real.norm_eq_abs]
  have hi' : Integrable F := (hi _).sub (hi _)
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral hi'.norm (Eventually.of_forall fun y => norm_nonneg _)).trans ?_)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.closedBall x 1)
    (f := fun y => ‖F y‖) (by rw [hv]; exact ENNReal.ofReal_lt_top)
    (fun y _ => by
      rw [norm_norm,Real.norm_eq_abs]
      exact power_bound (hj.covariance hg hk) p (x-y))
  rw [Measure.real,hv,ENNReal.toReal_ofReal (by norm_num)] at hb
  rw [Real.norm_eq_abs] at hb
  exact (le_trans (le_abs_self _) hb).trans_eq (by ring)

def gL (O : Orbit P ε) (k : ℕ) := (((P.L:ℝ)^ε:ℝ):ℂ) * (O.x k).g
def mL (O : Orbit P ε) (k : ℕ) := (((P.L:ℝ)^((3+ε)/2):ℝ):ℂ) * (O.x k).m

structure Parameters (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (b d : ℝ) : Prop where
  quartic : Near b d (gL O k) (gL O k)
  mass : Near b d (mL O k) (mL O k)
  cov : Near b d ((O.J k).D.cov.Cp 0) (J.D.cov.Cp 0)
  sectionBound : ∀ p ∈ range 5, ∀ W x, Near b d (sec O (O.J k) p W x) (sec O J p W x)

lemma close_bound {x y : ℕ → ℂ} (h : Close x y) :
    ∃ a ≥ (1:ℝ), ∀ d > (0:ℝ), ∀ᶠ k in atTop, Near a d (x k) (y k) := by
  obtain ⟨a,_,ha⟩ := finite_close (fun _ : Unit => x) (fun _ => y) (fun _ => h)
  refine ⟨max 1 a,le_max_left ..,fun d hd => ?_⟩
  filter_upwards [ha d hd] with k hk
  obtain ⟨h₁,h₂,h₃⟩ := hk ()
  exact ⟨h₁.trans (le_max_right ..),h₂.trans (le_max_right ..),
    h₃.trans (le_mul_of_one_le_left hd.le (le_max_left ..))⟩

theorem parameters (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    ∃ b ≥ (1:ℝ), ∀ d > (0:ℝ), ∀ᶠ k in atTop, Parameters O J k b d := by
  obtain ⟨a,ha,H⟩ := close_bound ((g_close O).map
    (f := fun z => (((P.L:ℝ)^ε:ℝ):ℂ) * z) (by fun_prop))
  obtain ⟨b,hb,K⟩ := close_bound ((m_close O).map
    (f := fun z => (((P.L:ℝ)^((3+ε)/2):ℝ):ℂ) * z) (by fun_prop))
  obtain ⟨c,hc,V⟩ := close_bound ((cp_close hj hg).map Complex.continuous_ofReal)
  let u (p : ℕ) := ∫ z, ‖covariancePower P.L (scalingDimension ε) J.D.cov p z‖
  have hp (p) : 0 ≤ u p := integral_nonneg fun _ => norm_nonneg _
  let B := max (max a b) (max c (1 + ∑ p ∈ range 5, u p))
  have h₁ : a ≤ B := (le_max_left ..).trans (le_max_left ..)
  have h₂ : b ≤ B := (le_max_right ..).trans (le_max_left ..)
  have h₃ : c ≤ B := (le_max_left ..).trans (le_max_right ..)
  have h₄ : 1 + ∑ p ∈ range 5, u p ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨B,ha.trans h₁,fun d hd => ?_⟩
  have hv := (eventually_all_finset (range 5)).mpr fun p _ =>
    (decay O (8 * vpCost P.L (scalingDimension ε) (N.U*(1+N.W)) p)).eventually_le_const
      (lt_min one_pos hd)
  filter_upwards [H d hd,K d hd,V d hd,hv,eventually_gt_atTop 0] with k hK hM hV hk hk'
  refine ⟨hK.mono hd.le h₁,hM.mono hd.le h₂,hV.mono hd.le h₃,fun p hP W x => ?_⟩
  have hu := single_le_sum (s := range 5) (f := u) (fun i _ => hp i) hP
  have hz : |sec O J p W x| ≤ u p := covarianceSection_bound J.D P.odd.pos p W x
  have he := (sec_gap hj hg hk'.ne' p W x).trans (hk _ hP)
  apply Near.ofReal
  · exact (norm_le_norm_sub_add (sec O (O.J k) p W x) (sec O J p W x)).trans ((add_le_add (he.trans (min_le_left ..))
      (hz.trans hu)).trans h₄)
  · exact hz.trans (hu.trans ((le_add_of_nonneg_left zero_le_one).trans h₄))
  · exact (he.trans (min_le_right ..)).trans (le_mul_of_one_le_left hd.le (ha.trans h₁))

end
end ConformalPhi4.Flow.FC.UV.Bulk
