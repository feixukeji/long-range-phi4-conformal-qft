import ConformalPhi4.UV.Marked.Physical

/-! 任意固定阶导数的移位误差都对剩余深度 m 一致。
因此两侧高斯因子有相同的联合极限。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {J : O.S.rg.Shell} {f : Test} {C : ℝ}

def referenceShift (D : DCutoff) (O : Orbit P e) (n m : ℕ) (f : Test) :=
  cvl (comparisonKernel D O n m) (raw f)

lemma reference_zero (D : DCutoff) (O : Orbit P e) (n : ℕ) (f : Test) :
    referenceShift D O n 0 f = Limit.H D
      (show 1 ≤ 2*scalingDimension e by rw [← O.S.M.delta]; linarith [O.S.delta_bounds.1])
      P.L1.le n f := by
  unfold referenceShift comparisonKernel Limit.H smear
  simp only [pow_zero,inv_one]

lemma reference_variance (D : DCutoff) (O : Orbit P e) (n m : ℕ) (f : Test) :
    Limit.variance D (scalingDimension e) P.L n m f =
      ∫ x, (raw f : E3 → ℝ) x * (referenceShift D O n m f : E3 → ℝ) x := by
  rw [Limit.variance,← int_R3]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [referenceShift,cvl_apply' (comparison_cs ..),← int_R3]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [comparisonKernel,slice_eq,map_sub]
  rfl

lemma convolve_sub {F G : Sm} (hF : Cs F) (hG : Cs G) (u : Sm) :
    cvl F u - cvl G u = cvl (F-G) u := by
  have hh : Cs (F-G) := hF.sub hG
  ext x
  change (cvl F u : E3 → ℝ) x - (cvl G u : E3 → ℝ) x = _
  rw [cvl_apply hF,cvl_apply hG,cvl_apply hh,
    ← integral_sub (cvl_int hF x) (cvl_int hG x)]
  exact integral_congr_ae (ae_of_all _ fun x => (sub_mul ..).symm)

theorem shift_bound (H : Ready W w e)
    (hC : ∀ i, (∫ x, |diffBand O D i x|) ≤ C)
    (hf : HasCompactSupport f) (n m : ℕ) (l : List (Fin 3)) {M : ℝ}
    (hm : 0 ≤ M) (hp : ∀ x, |(pw l (raw f) : E3 → ℝ) x| ≤ M) (x : E3) :
    |(pw l (physicalShift H O n (n+m) f - referenceShift D O n m f) : E3 → ℝ) x| ≤
      ((P.L:ℝ)^n)^(2*scalingDimension e-3) * C * M := by
  have hu := physical_cs H O n m
  have hv := comparison_cs D O n m
  have hw : Cs (physicalKernel H O n (n+m) - comparisonKernel D O n m) := hu.sub hv
  rw [shift_formula H O n m hf,referenceShift,convolve_sub hu hv,pw_cvl_right hw]
  refine (cvl_bd hw (fun _ _ => hp _)).trans (mul_le_mul_of_nonneg_right ?_ hm)
  exact (physical_gap H O D n m).le.trans
    (mul_le_mul_of_nonneg_left (hC _) (by positivity))

lemma shifted_limit (H : Ready W w e) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hf : HasCompactSupport f) (l : List (Fin 3))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ m x,
      |(pw l (physicalShift H O n (n+m) f - referenceShift D O n m f) : E3 → ℝ) x| ≤ δ := by
  obtain ⟨C,_,hc⟩ := bands_integral hj hg
  obtain ⟨M,hm,hM⟩ := CD.ex_sup (pw_cpt (raw_compact hf) l)
  have he : 2*scalingDimension e-3 < 0 := by rw [← O.S.M.delta]; linarith [O.S.delta_bounds.2]
  have ht := (((tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
    (tendsto_pow_atTop_atTop_of_one_lt P.L1)).mul_const C).mul_const M
  rw [zero_mul,zero_mul] at ht
  simp only [Function.comp_def,neg_neg] at ht
  filter_upwards [ht.eventually_le_const hd] with n hn m x
  exact (shift_bound H (fun i => (hc i).2) hf n m l hm hM x).trans hn

theorem variance_gap (H : Ready W w e) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hf : HasCompactSupport f) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ m, |varianceAt H O n (n+m) f -
      Limit.variance D (scalingDimension e) P.L n m f| ≤ δ := by
  let T := ∫ x, |(raw f : E3 → ℝ) x|
  have ht : 0 ≤ T := integral_nonneg fun _ => abs_nonneg _
  let a := δ/(T+1)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [shifted_limit H hj hg hf [] ha] with n hn m
  have hi (F : Sm) : Integrable (fun x => (raw f : E3 → ℝ) x * (F : E3 → ℝ) x) :=
    ((sm_cont _).mul (sm_cont _)).integrable_of_hasCompactSupport (raw_compact hf).mul_right
  have hv := ((sm_cont _).integrable_of_hasCompactSupport (μ := volume) (raw_compact hf)).abs
  rw [variance_formula H O,reference_variance D O,← integral_sub (hi _) (hi _),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hv.mul_const a) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (hn m x) (abs_nonneg _)
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : T ≤ T+1) ha.le).trans_eq
    (mul_div_cancel₀ δ (by positivity))

theorem joint_variance (H : Ready W w e) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hf : HasCompactSupport f) :
    ∃ b, Tendsto (fun p : ℕ × ℕ => Limit.variance D (scalingDimension e) P.L p.1 p.2 f)
      atTop (𝓝 b) ∧ Tendsto (fun p : ℕ × ℕ => varianceAt H O p.1 (p.1+p.2) f) atTop (𝓝 b) := by
  have hl : 1 ≤ 2*scalingDimension e := by rw [← O.S.M.delta]; linarith [O.S.delta_bounds.1]
  have hu : 2*scalingDimension e ≤ 3/2 := by rw [← O.S.M.delta]; linarith [O.S.delta_bounds.2]
  obtain ⟨_,_,hm⟩ := boundedTest_of_compact hf
  obtain ⟨b,hb,_⟩ := variance_joint D hl P.L1 hu hf hm.mass hm.sup
  refine ⟨b,hb,Metric.tendsto_nhds.mpr fun δ hd => ?_⟩
  have hh := half_pos hd
  have ht : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  filter_upwards [ht.eventually (variance_gap H hj hg hf hh),Metric.tendsto_nhds.mp hb _ hh]
    with p hp hq
  exact (dist_triangle _ (Limit.variance D (scalingDimension e) P.L p.1 p.2 f) _).trans_lt
    ((add_lt_add_of_le_of_lt (by rw [Real.dist_eq]; exact hp p.2) hq).trans_eq (add_halves _))

end
end ConformalPhi4.Flow.FC.UV.Marked
