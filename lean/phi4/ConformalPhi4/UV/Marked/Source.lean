import ConformalPhi4.UV.Marked.Laplace

/-! 一旦活跃细块覆盖外源的支集，裸四次势给出所有实指数的可积性。
这里的常数允许随胞腔数增长，只用于识别有限体积的公式。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Flow.FC.UV.Marked
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {s : SD} (v : VB s) {j R : ℕ} {f : E3 → ℝ}

lemma source_block (φ : Sm) (x : Blk) (hx : x.lev = 0) (hf : Continuous f) {M : ℝ}
    (hm : ∀ y, |f y| ≤ M) :
    (∫ y in cb x, |(φ:E3 → ℝ) y * f y|) ≤
      v.g₀/2 * en v.P.dφ s.L φ x + (M^2/(2*v.g₀)+v.g₀/2) := by
  have he := cb_en (P := v.P) s.odd x φ
  have hv (y : E3) : (fsp v.P s.L s.odd).evj x.lev y φ = (φ:E3 → ℝ) y := by
    change (s.L:ℝ)^((x.lev:ℝ)*v.P.dφ) * (φ:E3 → ℝ) ((s.L:ℝ)^x.lev • y) = _
    simp [hx]
  simp_rw [hv] at he
  rw [← he,← integral_const_mul]
  let b := M^2/(2*v.g₀)+v.g₀/2
  have hb : (∫ _ : E3 in cb x, b) = b := by simp
  erw [← show (∫ _ : E3 in cb x, b) = M^2/(2*v.g₀)+v.g₀/2 from hb,
    ← integral_add (ct_cb (((sm_cont φ).pow 4).const_mul _) x) (integrable_const _)]
  refine integral_mono ((ct_cb ((sm_cont φ).mul hf) x).abs)
    (ct_cb ((((sm_cont φ).pow 4).const_mul _).add continuous_const) x) fun y => ?_
  let t := (φ:E3 → ℝ) y
  have hu : |t * f y| ≤ |t| *M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hm y) (abs_nonneg _)
  refine hu.trans ?_
  have hp := v.g0
  change |t| * M ≤ v.g₀/2 * t^4 + (M^2/(2*v.g₀) + v.g₀/2)
  have hh : t^2 ≤ t^4+1 := by nlinarith [sq_nonneg (t^2-1/2)]
  have ha : |t| * M ≤ v.g₀/2*t^2+M^2/(2*v.g₀) := by
    field_simp
    nlinarith [sq_nonneg (v.g₀*|t|-M),show v.g₀^2*|t|^2=v.g₀^2*t^2 by rw [sq_abs]]
  nlinarith

lemma absorbed (h : Tst f R) (hf : Continuous f)
    (hc : Bxk R ⊆ act (boxes s.L j) 0) :
    ∃ C, ∀ φ, |Real.exp (ell f φ) * Real.exp (action v j φ)| ≤ C := by
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0:E3) (R:ℝ)).exists_bound_of_continuousOn hf.continuousOn
  have hb (y) : |f y| ≤ max M 0 := by
    by_cases hy : ‖y‖ ≤ R
    · exact (hm y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left ..)
    rw [h.supp y (lt_of_not_ge hy),abs_zero]; exact le_max_right ..
  let S := act (boxes s.L j) 0
  let b := (max M 0)^2/(2*v.g₀)+v.g₀/2 + (v.A₀^2/(2*v.g₀)+v.A₀)
  refine ⟨Real.exp (∑ _x ∈ S, b),fun φ => ?_⟩
  rw [← Real.exp_add,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  let F := fun y => |(φ:E3 → ℝ) y * f y|
  have hi : Integrable F := (h.mul_int φ).abs
  have hx : ell f φ ≤ ∑ x ∈ S, ∫ y in cb x, F y := by
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    have hg (x) (_ : x ∈ S) := hi.indicator (cb_meas x)
    simp_rw [← integral_indicator (cb_meas _)]
    rw [← integral_finsetSum _ hg]
    refine integral_mono hi (integrable_finsetSum _ hg) (fun y => ?_)
    have hn (x) (_ : x ∈ S) : 0 ≤ (cb x).indicator F y :=
      Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    by_cases hy : ‖y‖ ≤ R
    · obtain ⟨x,hx,hxy⟩ := Bxk_cov hy
      exact (Set.indicator_of_mem hxy F).symm.le.trans (single_le_sum hn (hc hx))
    simp only [F,h.supp y (lt_of_not_ge hy),mul_zero,abs_zero]
    exact sum_nonneg hn
  refine (add_le_add_left hx _).trans ?_
  rw [action,← sum_add_distrib]
  refine sum_le_sum fun x hxs => ?_
  have ha := source_block v φ x (mem_act.mp hxs).1 hf hb
  rw [v.Veq]
  have hl := V_lo (P := v.P) s.odd v.g0 (v.good x.lev) x φ
  unfold b F
  linarith

lemma cover (s : SD) (R : ℕ) : ∀ᶠ j in atTop, Bxk R ⊆ act (boxes s.L j) 0 := by
  filter_upwards [boxes_cover s.odd s.large R] with j hj x hx
  obtain ⟨ha,hb,_⟩ := mem_mg.mp (hj hx)
  exact mem_act.mpr ⟨ha,hb⟩

theorem eventually_fits (h : Tst f R) (hf : Continuous f) :
    ∀ᶠ j : ℕ in atTop, fits (law v j) (ell f) 1 := by
  filter_upwards [cover s R] with j hj
  obtain ⟨C,hC⟩ := absorbed v h hf hj
  have hi : Integrable (fun ζ => Real.exp (action v j ζ)) (roll v j j) :=
    Integrable.of_bound (action_meas v j).exp.aestronglyMeasurable (cost v j) (ae_of_all _ (action_bound v j))
  unfold fits law
  rw [integrable_tilted_iff hi]
  simp only [one_mul,smul_eq_mul,mul_comm (Real.exp (action v j _))]
  exact Integrable.of_bound (h.meas.exp.mul (action_meas v j).exp).aestronglyMeasurable
    C (ae_of_all _ hC)

end
end ConformalPhi4.Flow.FC.UV.Marked
