import ConformalPhi4.BMS.TaylorField
import ConformalPhi4.WardSharpIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! 复参数的解析性。利用一步余项的统一界，将逐场的复可微性
沿实方向逐阶传给混合喷射；最高阶也无需再加一阶导数。 -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling GaussianSquare
noncomputable section
set_option maxHeartbeats 1000000

variable {U : Set ℂ}

theorem bounded_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (hU : IsOpen U) {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (ht : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (f z)))
    {C : ℝ} (hb : ∀ᶠ i in l, ∀ z ∈ U, ‖F i z‖ ≤ C) :
    DifferentiableOn ℂ f U := by
  suffices TendstoLocallyUniformlyOn F f l U from this.differentiableOn hd hU
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he x hx
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hu : Metric.ball x r ⊆ U := (Metric.ball_subset_ball (half_le_self hR.le)).trans hsub
  have hlocal : ∀ᶠ i in l, ∀ y ∈ Metric.ball x r,
      dist (F i y) (F i x) ≤ C/r * dist y x := by
    filter_upwards [hd,hb] with i hi hbi
    have hder (w : ℂ) (hw : w ∈ Metric.ball x r) : ‖deriv (F i) w‖ ≤ C/r := by
      have hc : Metric.closedBall w r ⊆ U := by
        intro z hz
        apply hsub
        rw [Metric.mem_ball] at hw ⊢
        rw [Metric.mem_closedBall] at hz
        exact (dist_triangle z w x).trans_lt (by unfold r at *; linarith)
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hi.diffContOnCl_ball hc)
        (fun z hz => hbi z (hc (Metric.sphere_subset_closedBall hz)))
    intro y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hi.differentiableAt (hU.mem_nhds (hu hw))) hder
      (Metric.mem_ball_self hr) hy
  have hlt : ∀ᶠ y in 𝓝 x, C/r * dist y x < ε/3 :=
    (show Continuous (fun y => C/r * dist y x) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using (div_pos he (by norm_num : (0:ℝ) < 3)) :
        C/r * dist x x < ε/3))
  refine ⟨Metric.ball x r ∩ {y | C/r * dist y x < ε/3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (Metric.ball_mem_nhds _ hr) hlt),?_⟩
  filter_upwards [hlocal,Metric.tendsto_nhds.mp (ht x hx) (ε/3) (by positivity)] with i hi hix
  rintro y ⟨hy,hy'⟩
  have hlim := le_of_tendsto ((ht y (hu hy)).dist (ht x hx))
    (hlocal.mono fun _ h => h y hy)
  refine (dist_triangle (f y) (f x) (F i y)).trans_lt ?_
  have h'' := dist_triangle (f x) (F i x) (F i y)
  rw [dist_comm (f x) (F i x),dist_comm (F i x) (F i y)] at h''
  change C/r * dist y x < ε/3 at hy'
  linarith only [hlim,h'',hi y hy,hy',hix]

variable {n σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X

private lemma directional_derivative {f : V → ℂ} (hf : ContDiff ℝ n f)
    {j : ℕ} (hj : j < n) (x : V) (v : Fin (j+1) → V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (x+s • v 0) (Fin.tail v))
      (iteratedFDeriv ℝ (j+1) f (x+t • v 0) v) t := by
  rw [iteratedFDeriv_succ_apply_left]
  have hd := hf.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast hj) (x+t • v 0)
  have hx : HasDerivAt (fun s : ℝ => x+s • v 0) (v 0) t := by
    simpa using ((hasDerivAt_id' t).smul_const (v 0)).const_add x
  exact (hd.hasFDerivAt.continuousMultilinear_apply_const (Fin.tail v)).comp_hasDerivAt t hx

private lemma interval_bound (B : TraceBound σ hσ X) {F : ℂ → V → ℂ}
    {h κ : ℝ} (hh : 0 < h) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ z ∈ U, fieldNorm n h κ (F z) ≤ C)
    (x w : V) {j : ℕ} (hj : j ≤ n) (v : Fin j → V) :
    ∃ M : ℝ, ∀ z ∈ U, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedFDeriv ℝ j (F z) (x+t • w) v‖ ≤ M := by
  obtain ⟨D,hD,hd⟩ := B
  have hc : Continuous (fun t : ℝ => largeReg κ (x+t • w)) :=
    ((grad_continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).const_mul κ).rexp
  obtain ⟨b,hb'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1:ℝ) 1) hc.continuousOn
  have hq : 0 < h^j / (j.factorial:ℝ) := by positivity
  let a := (h^j/(j.factorial:ℝ))⁻¹ * (C.toReal * |b|)
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨(D+1)^j * a * ∏ i, ‖v i‖,fun z hz t ht => ?_⟩
  let y := x+t • w
  let J := iteratedFDeriv ℝ j (F z) y
  have he : ENNReal.ofReal (h^j/j.factorial) * sharp (directionNorm σ hσ X) J ≤
      ENNReal.ofReal (C.toReal * |b|) := by
    have hr : 0 < largeReg κ y := Real.exp_pos _
    have hf : fieldJet n h (F z) y ≤ C * ENNReal.ofReal (largeReg κ y) :=
      (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp
        ((le_iSup (fun ψ => fieldJet n h (F z) ψ / ENNReal.ofReal (largeReg κ ψ)) y).trans (hb z hz))
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
    refine le_trans ?_ (hf.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans ((hb' t ht).trans (le_abs_self _)))) zero_le))
    exact single_le_sum (f := fun k => ENNReal.ofReal (h^k/k.factorial) *
      sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ k (F z) y)) (fun _ _ => zero_le)
        (mem_range.mpr (Nat.lt_succ_of_le hj))
  have hv : sharp (directionNorm σ hσ X) J ≤ ENNReal.ofReal a := by
    unfold a
    rw [ENNReal.ofReal_mul (inv_pos.mpr hq).le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he zero_le)
    rw [← mul_assoc,← ENNReal.ofReal_mul (inv_pos.mpr hq).le,inv_mul_cancel₀ hq.ne',
      ENNReal.ofReal_one,one_mul]
  have ho := opNorm_of_sharp (by positivity : 0 < D+1)
    (fun u => (hd u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) ha hv
  exact (J.le_opNorm v).trans (mul_le_mul_of_nonneg_right ho (by positivity))

theorem analytic_jet (B : TraceBound σ hσ X) (hU : IsOpen U) {F : ℂ → V → ℂ}
    {h κ : ℝ} (hh : 0 < h) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ z ∈ U, fieldNorm n h κ (F z) ≤ C)
    (hs : ∀ z ∈ U, ContDiff ℝ n (F z))
    (ha : ∀ x, DifferentiableOn ℂ (fun z => F z x) U)
    (x : V) (j : ℕ) (hj : j ≤ n) (v : Fin j → V) :
    AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ j (F z) x v) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  induction j generalizing x with
  | zero => simpa only [iteratedFDeriv_zero_apply] using ha x
  | succ j ih =>
    let g (t : ℝ) (z : ℂ) := iteratedFDeriv ℝ j (F z) (x+t • v 0) (Fin.tail v)
    let Q (t : ℝ) (z : ℂ) := (t⁻¹:ℝ) • (g t z - g 0 z)
    have hg (t : ℝ) : DifferentiableOn ℂ (g t) U := ih _ (by omega) _
    obtain ⟨M,hM⟩ := interval_bound B hh hC hb x (v 0) hj v
    refine bounded_limit (l := 𝓝[≠] (0:ℝ)) hU (F := Q) (C := M) ?_ ?_ ?_
    · refine Eventually.of_forall fun t => ?_
      simp only [Q,Complex.real_smul]
      exact ((hg t).sub (hg 0)).const_mul ((t⁻¹:ℝ):ℂ)
    · intro z hz
      simpa only [zero_add,zero_smul,add_zero,Q,g] using
        (directional_derivative (hs z hz) hj x v 0).tendsto_slope_zero
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) one_pos)] with t ht ht' z hz
      have hu (s) := directional_derivative (hs z hz) hj x v s
      have hi := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (f := fun s => g s z) (fun s _ => (hu s).differentiableAt)
        (fun s hu' => by rw [(hu s).deriv]; exact hM z hz s hu')
        (by norm_num : (0:ℝ) ∈ Set.Icc (-1:ℝ) 1) ht'
      rw [sub_zero] at hi
      rw [show Q t z = t⁻¹ • (g t z - g 0 z) from rfl,norm_smul,norm_inv,
        inv_mul_le_iff₀ (norm_pos_iff.mpr (show t ≠ 0 from ht)),mul_comm]
      exact hi

end
end ConformalPhi4.BMS.Order
