import ConformalPhi4.UV.Prefix.Probe
import ConformalPhi4.UV.Prefix.Gas

/-! 中心剩余类上的 Wick 多项式差给出主项。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff Tiling BMS Volume Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {a : ℕ} [NeZero a] {D : DCutoff} {ρ : Mollifier R3}
  {N : NoiseBasis ρ} {P : Plan N} {ε g m : ℝ} {A : D.Dynamics P ε} {n : ℕ}

lemma off_weight (A : D.Dynamics P ε) (g m t : ℝ) (n : ℕ) {i : Site a} (hi : i ≠ 0) :
    siteWeight a A g m n (probeAt D t a) i = siteWeight a A g m n 0 i := by
  have he : Disjoint (project a central) {i} := by
    rw [project_central,disjoint_singleton_right]; simpa using hi
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe (region 1 {i})) inferInstance
  have hm := (sees_self {i}).bare (quartic A g m n) (massTerm A g m n)
    (D.P (scalingDimension ε) 0 1 0) (mem_singleton_self i)
  obtain ⟨f,_,hf⟩ := hm.exists_eq_measurable_comp
  have hw := wrap_off (probe_confined D t) he 0
  rw [zero_add] at hw
  exact (congrFun hf (probeAt D t a)).trans ((congrArg f hw).trans (congrFun hf 0).symm)

lemma off_kernel (A : D.Dynamics P ε) (g m t : ℝ) (n : ℕ) [NeZero P.L]
    {X : Finset (Site a)} (hx : 0 ∉ X) :
    torusK A g m n a X (probeAt D t a) = torusK A g m n a X 0 := by
  have he : Disjoint (project a central) X := by rwa [project_central,disjoint_singleton_left]
  have hu := (torusK_local A g m n).off (probe_confined D t) he 0
  rw [zero_add] at hu
  exact hu

def changeAt (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (t : ℝ) :=
  firstOrder (quartic A g m n) (massTerm A g m n)
    (D.P (scalingDimension ε) 0 1 0) (powerInt D 2) (powerInt D 4) t

lemma action_change (ha : 3 ≤ a) (D : DCutoff) (g m c t : ℝ) :
    (∫ x in cell a, density g m c 0 x) - (∫ x in cell a, density g m c (probeAt D t a) x) =
      firstOrder g m c (powerInt D 2) (powerInt D 4) t := by
  have hi (j : ℕ) (hj : j ≠ 0) : Integrable (fun x => D.g x ^ j) := by
    apply (D.smooth.continuous.pow j).integrable_of_hasCompactSupport
    exact HasCompactSupport.intro (isCompact_closedBall 0 (1/2)) fun y hy => by
      rw [Pi.pow_apply,D.support y (by simpa [Metric.mem_closedBall] using hy),zero_pow hj]
  have he (j : ℕ) (hj : j ≠ 0) : (∫ x in cell a, D.g x ^ j) = powerInt D j := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hh : 1/2 < ‖x‖ := by
      by_contra! h
      apply hx
      have hl : (3:ℝ) ≤ a := by exact_mod_cast ha
      intro i
      have hv : |x i| ≤ 1/2 := (PiLp.norm_apply_le x i).trans h
      exact ⟨by linarith [(abs_le.mp hv).1],by linarith [(abs_le.mp hv).2]⟩
    rw [D.support _ hh,zero_pow hj]
  rw [← integral_sub (cell_integrable (density_cont ..) _) (cell_integrable (density_cont ..) _)]
  let d := -t^4*g
  let b := t^2*(6*c*g-m)
  refine Eq.trans (b := ∫ x in cell a, d * D.g x^4 + b * D.g x^2) ?_ ?_
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (cell_meas _)] with x hx
    simp only [density,probe_cell ha D t hx,show eval 0 x = 0 from rfl,wick4,wick2,d,b]
    ring
  rw [integral_add ((hi 4 (by decide)).integrableOn.const_mul _)
    ((hi 2 (by decide)).integrableOn.const_mul _),integral_const_mul,integral_const_mul,
    he 4 (by decide),he 2 (by decide)]
  rfl

lemma central_weight (ha : 3 ≤ a) (A : D.Dynamics P ε) (g m t : ℝ) (n : ℕ) :
    siteWeight a A g m n (probeAt D t a) 0 =
      (Real.exp (changeAt A g m n t) : ℂ) * siteWeight a A g m n 0 0 := by
  let c := D.P (scalingDimension ε) 0 1 0
  let w := fun φ => Volume.action (a := a) (quartic A g m n) (massTerm A g m n) c φ
  have hoff (i : Site a) (hi : i ≠ 0) : w 0 i = w (probeAt D t a) i := by
    have he := off_weight A g m t n hi
    unfold siteWeight bare at he
    exact neg_injective (Real.exp_injective (Complex.ofReal_injective he.symm))
  have hh : w 0 0 - w (probeAt D t a) 0 = changeAt A g m n t := by
    rw [← sum_eq_single_of_mem 0 (mem_univ _) (f := fun i => w 0 i - w (probeAt D t a) i)
      (fun i _ hi => sub_eq_zero.mpr (hoff i hi)),sum_sub_distrib]
    unfold w c
    rw [sum_action D,sum_action D]
    exact action_change ha D _ _ _ _
  rw [← hh]
  change (Real.exp (-(w (probeAt D t a) 0)) : ℂ) =
    _ * (Real.exp (-(w 0 0)) : ℂ)
  rw [← Complex.ofReal_mul,← Real.exp_add]
  congr 2; ring

def changePrice (D : DCutoff) (P : Plan N) (t : ℝ) :=
  (|t|^4 * |powerInt D 4| + |t|^2 * |powerInt D 2|) * P.coeff

lemma change_bound (h : Through A g m n) (t : ℝ) :
    |changeAt A g m n t| ≤ changePrice D P t * ε := by
  have hh := terminal_good_through h
  have hg : |quartic A g m n| ≤ P.coeff*ε := (hh.A0 (half_pos A.S.pos)).2
  have hm : |6 * D.P (scalingDimension ε) 0 1 0 * quartic A g m n - massTerm A g m n| ≤
      P.coeff * ε := by
    rw [abs_sub_comm,mul_right_comm,← wick_eq A]; exact hh.c2
  unfold changeAt firstOrder
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_pow,abs_mul,abs_mul,abs_pow]
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (by positivity)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
      (abs_nonneg _))).trans_eq ?_
  unfold changePrice; ring

end
end ConformalPhi4.Flow.FC.UV
