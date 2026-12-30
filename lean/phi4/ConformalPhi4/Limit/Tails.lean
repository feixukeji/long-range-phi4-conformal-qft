import ConformalPhi4.Limit.ClusterFields

/-! 取无限空间窗的三个可积性结论，在固定 n,m 下对两种场同时有效。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff
variable {t s Z : ℝ} {r : ResponseFields}

lemma growth_cont : Continuous growth2 := by unfold growth2; fun_prop

lemma weighted_space (ht : 0 < t) :
    Integrable (fun x : E3 => growth2 x * spaceWeight (t • x)) := by
  let c := min 1 (Real.log 2 * t / 6)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc : 0 < c := by unfold c; positivity
  have hu : c ≤ 1 := min_le_left _ _
  have hv : 6*c ≤ Real.log 2 * t := by
    have h : c ≤ Real.log 2 * t / 6 := min_le_right _ _
    linarith
  have hw : Continuous (fun z : E3 => growth2 z * spaceWeight (t • z)) := by
    unfold spaceWeight growth2; fun_prop (disch := norm_num)
  refine (wt4_int.const_mul ((c^6)⁻¹)).mono' hw.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hd : c * (1+‖z‖) ≤ Real.exp (c*‖z‖) := by linarith [Real.add_one_le_exp (c*‖z‖)]
  have h := pow_le_pow_left₀ (by positivity) hd 6
  rw [mul_pow,← Real.exp_nat_mul] at h
  have h' : c^6 * (1+‖z‖)^6 ≤ Real.exp (Real.log 2 * (t*‖z‖)) :=
    h.trans (Real.exp_le_exp.mpr (by push_cast; linarith [mul_le_mul_of_nonneg_right hv (norm_nonneg z)]))
  rw [Real.norm_of_nonneg (mul_nonneg (growth2_nn _) (spaceWeight_pos _).le),growth2,
    spaceWeight,norm_smul,Real.norm_of_nonneg ht.le,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),wt4,Real.rpow_neg (by positivity),Real.rpow_ofNat]
  field_simp
  rw [show Real.log 2 * (t*‖z‖) = ‖z‖ * Real.log 2 * t by ring] at h'
  linarith only [h']

lemma cluster_int (ht : 0 < t) (hz : 0 ≤ Z) {F : E3 → ℝ} (hm : Measurable F)
    (h : ClusterAt t Z (fun x _ => F x)) :
    Integrable (fun x => growth2 x * F x) := by
  obtain ⟨B,_,hB⟩ := h
  refine ((weighted_space ht).const_mul B).mono' (growth_cont.measurable.mul hm).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (growth2_nn _),mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hB x x (by simpa)) (growth2_nn _)

lemma cluster_tube (ht : 0 < t) (hr : RegularFields r)
    (h : ClusterAt t s⁻¹ (fun x y => r.Q (x,y))) :
    Integrable (fun p => tubeWeight s p * r.Q p) := by
  obtain ⟨B,_,hB⟩ := h
  let χ := (Metric.closedBall (0:E3) s⁻¹).indicator (fun _ => (1:ℝ))
  have hc : Measurable χ := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hi : Integrable χ := (integrableOn_const
    (C := (1:ℝ)) (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  let F := fun p : E3 × E3 => χ (p.2-p.1) * (growth2 p.1 * r.Q p)
  have hf : Integrable F (volume.prod volume) := by
    have h1 := ((weighted_space ht).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hi).swap
    have hm : Measurable F := (hc.comp (measurable_snd.sub measurable_fst)).mul
      ((growth_cont.measurable.comp measurable_fst).mul hr.pair.1)
    refine (h1.const_mul B).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖F p‖ ≤ B * (growth2 p.1 * spaceWeight (t • p.1) * χ (p.2-p.1))
    by_cases hp : ‖p.1-p.2‖ ≤ s⁻¹
    · have he : χ (p.2-p.1) = 1 := Set.indicator_of_mem
        (Metric.mem_closedBall.mpr (by rw [dist_zero_right,norm_sub_rev]; exact hp)) _
      unfold F; rw [he,one_mul,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (growth2_nn _),mul_left_comm B]
      exact mul_le_mul_of_nonneg_left (hB p.1 p.2 hp) (growth2_nn _)
    have he : χ (p.2-p.1) = 0 := Set.indicator_of_notMem (by
      rw [Metric.mem_closedBall,dist_zero_right,norm_sub_rev]; exact hp) _
    simp only [F,he,mul_zero,zero_mul,norm_zero,le_refl]
  have he (p : E3 × E3) : tubeWeight s p * r.Q p = F p + F p.swap := by
    rcases p with ⟨x,y⟩
    simp only [F,tubeWeight,χ,Set.indicator,Metric.mem_closedBall,dist_zero_right,hr.symm y x,
      Prod.swap_prod_mk,norm_sub_rev y x]
    split <;> ring
  exact (hf.add hf.swap).congr (ae_of_all _ fun p => (he p).symm)

variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {D : DCutoff} {K : ℝ}

theorem Input.tails (h : Input D P) (hm : Volume.MarkInput D P K) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ), A.Critical g μ → 0 < g →
    ∀ (n m : ℕ) (γ : ℕ → Measure Sm), (∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q)) →
    ∀ f : Test, HasCompactSupport f →
      let r := actual D (BMS.scalingDimension ε) g μ P.L n m γ f
      RegularFields r ∧ Tails r (lowerScale P.L n m) := by
  filter_upwards [h.clustering hm,h.degreeSix] with ε hcl hd
  intro A g μ hc hg n m γ law f hf r
  have hγ (q) := (law q).1
  let Δ := BMS.scalingDimension ε
  let W := weightAt D Δ g μ P.L n m
  let Z := (lowerScale P.L n m)⁻¹
  have hz : 0 ≤ Z := (inv_pos.mpr (lowerScale_pos P.odd.pos n m)).le
  have h₁ := hd A g μ hc hg n m γ law f hf
  have h₂ := hd A g μ hc hg n m γ law 0 HasCompactSupport.zero
  have hr : RegularFields r := fields_regular h₁ h₂ (weightAt_meas _ _ _ _ P.odd.pos n m hf)
    (weightAt_meas _ _ _ _ P.odd.pos n m (f := 0) HasCompactSupport.zero) ..
  have h' : ClusterSix γ (W f) (W 0) (spatialRate P.L (n+m)) Z :=
    fun j k hj => ⟨h₁ _ _ hj,h₂ _ _ hj,hcl A g μ hc hg n m γ law f hf Z hz j k hj⟩
  obtain ⟨hN,hH,hQ⟩ := h'.fields Δ g μ (D.P Δ 0 1 0)
  have ht := rate_pos P.odd.pos (n+m)
  exact ⟨hr,cluster_int ht hz hr.act.1 hN,cluster_int ht hz hr.diag.1 hH,cluster_tube ht hr hQ⟩

end
end ConformalPhi4.Limit
