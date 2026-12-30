/-
加权的一阶矩：近处用每个单位块的能量，远处用粗界。
-/
import ConformalPhi4.InsEn4

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 权。 -/
noncomputable def ww7 (y : E3) : ℝ := (1 + ‖y‖) ^ (-(7 : ℝ))

lemma ww7_pos (y : E3) : 0 < ww7 y := Real.rpow_pos_of_pos (by positivity) _

lemma ww7_cont : Continuous ww7 := Continuous.rpow_const (by fun_prop) fun y => Or.inl (by positivity : (1 + ‖y‖) ≠ 0)

lemma ww7_int : Integrable ww7 volume := integrable_one_add_norm (by simp; norm_num)

/-- 截断。 -/
noncomputable def eta (R : ℝ) (y : E3) : ℝ := max 0 (min 1 (R + 1 - ‖y‖))

lemma eta_cont (R : ℝ) : Continuous (eta R) := by unfold eta; fun_prop
lemma eta_nn (R : ℝ) (y : E3) : 0 ≤ eta R y := le_max_left _ _
lemma eta_le (R : ℝ) (y : E3) : eta R y ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma eta_one {R : ℝ} {y : E3} (h : ‖y‖ ≤ R) : eta R y = 1 := by
  unfold eta; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
lemma eta_zero {R : ℝ} {y : E3} (h : R + 1 ≤ ‖y‖) : eta R y = 0 := by
  unfold eta; exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma eta_cs (R : ℝ) {f : E3 → ℝ} (hf : Continuous f) : Integrable (fun y => eta R y * f y) volume :=
  ((eta_cont R).mul hf).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E3) (R + 1)) fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy; show eta R y * f y = 0; rw [eta_zero hy.le, zero_mul])

/-- 一阶矩的分解。 -/
theorem mom_bound {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → E3 → ℝ} (hXm : Measurable (Function.uncurry X)) (hXc : ∀ ω, Continuous (X ω)) {R B C₁ C₂ : ℝ}
    (hB : 0 ≤ B) (hC₂ : 0 ≤ C₂) (hnear : ∫⁻ ω, ENNReal.ofReal (∫ y, eta R y * (ww7 y * X ω y ^ 4)) ∂Q ≤ ENNReal.ofReal B)
    (hfar : ∀ y, ∫⁻ ω, ENNReal.ofReal |X ω y| ∂Q ≤ ENNReal.ofReal C₁) (hC : ∀ y : E3, R < ‖y‖ → C₁ ≤ C₂ * (1 + ‖y‖) ^ (3 : ℝ)) :
    ∫⁻ ω, (∫⁻ y, ENNReal.ofReal (|X ω y| * ww7 y)) ∂Q ≤ ENNReal.ofReal ((∫ y, ww7 y) + B + C₂ * ∫ y : E3, (1 + ‖y‖) ^ (-(4 : ℝ))) := by
  have hI4 : Integrable (fun y : E3 => (1 + ‖y‖) ^ (-(4 : ℝ))) volume := integrable_one_add_norm (by simp; norm_num)
  have hmX : Measurable fun q : Ω × E3 => |X q.1 q.2| := continuous_abs.measurable.comp hXm
  have hSm : MeasurableSet {y : E3 | R < ‖y‖} := measurableSet_lt measurable_const measurable_norm
  -- 逐点
  have h1 : ∀ ω y, ENNReal.ofReal (|X ω y| * ww7 y) ≤ ENNReal.ofReal (ww7 y) + ENNReal.ofReal (eta R y * (ww7 y * X ω y ^ 4)) + {y : E3 | R < ‖y‖}.indicator (fun y => ENNReal.ofReal (|X ω y| * ww7 y)) y := fun ω y => by
    have hw := ww7_pos y
    by_cases hy : R < ‖y‖
    · rw [indicator_of_mem (show y ∈ {y : E3 | R < ‖y‖} from hy)]; exact le_add_self
    · rw [indicator_of_notMem (show y ∉ {y : E3 | R < ‖y‖} from hy), add_zero, eta_one (not_lt.1 hy), one_mul, ← ENNReal.ofReal_add hw.le (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : |X ω y| ≤ 1 + X ω y ^ 4 := by
        have h3 : X ω y ^ 4 = |X ω y| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        rw [h3]; nlinarith [sq_nonneg (|X ω y| ^ 2 - 1), sq_nonneg (|X ω y| - 1), abs_nonneg (X ω y), sq_nonneg (|X ω y|)]
      nlinarith
  have mf : Measurable fun q : Ω × E3 => {y : E3 | R < ‖y‖}.indicator (fun y => ENNReal.ofReal (|X q.1 y| * ww7 y)) q.2 := by
    have e : (fun q : Ω × E3 => {y : E3 | R < ‖y‖}.indicator (fun y => ENNReal.ofReal (|X q.1 y| * ww7 y)) q.2) = (Prod.snd ⁻¹' {y : E3 | R < ‖y‖}).indicator fun q : Ω × E3 => ENNReal.ofReal (|X q.1 q.2| * ww7 q.2) := rfl
    rw [e]
    exact (hmX.mul (ww7_cont.measurable.comp measurable_snd)).ennreal_ofReal.indicator (measurable_snd hSm)
  have hw1 : ∫⁻ y : E3, ENNReal.ofReal (ww7 y) = ENNReal.ofReal (∫ y, ww7 y) := (ofReal_integral_eq_lintegral_ofReal ww7_int (ae_of_all _ fun y => (ww7_pos y).le)).symm
  have h2 : ∀ ω, ∫⁻ y, ENNReal.ofReal (|X ω y| * ww7 y) ≤ ENNReal.ofReal (∫ y, ww7 y) + ENNReal.ofReal (∫ y, eta R y * (ww7 y * X ω y ^ 4)) + ∫⁻ y, {y : E3 | R < ‖y‖}.indicator (fun y => ENNReal.ofReal (|X ω y| * ww7 y)) y := fun ω => by
    have c1 : Continuous fun y => eta R y * (ww7 y * X ω y ^ 4) := (eta_cont R).mul (ww7_cont.mul ((hXc ω).pow 4))
    have i1 : Integrable fun y => eta R y * (ww7 y * X ω y ^ 4) := eta_cs R (ww7_cont.mul ((hXc ω).pow 4))
    have k1 : Measurable fun y => ENNReal.ofReal (ww7 y) := ww7_cont.measurable.ennreal_ofReal
    have k2 : Measurable fun y => ENNReal.ofReal (ww7 y) + ENNReal.ofReal (eta R y * (ww7 y * X ω y ^ 4)) := k1.add c1.measurable.ennreal_ofReal
    refine (lintegral_mono (h1 ω)).trans ?_
    rw [lintegral_add_left k2, lintegral_add_left k1, hw1,
      ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun y => mul_nonneg (eta_nn R y) (mul_nonneg (ww7_pos y).le (by positivity)))]
  have mN : Measurable fun ω => ENNReal.ofReal (∫ y, eta R y * (ww7 y * X ω y ^ 4)) := by
    have : Measurable fun q : Ω × E3 => eta R q.2 * (ww7 q.2 * X q.1 q.2 ^ 4) := ((eta_cont R).measurable.comp measurable_snd).mul ((ww7_cont.measurable.comp measurable_snd).mul (hXm.pow_const 4))
    exact this.stronglyMeasurable.integral_prod_right'.measurable.ennreal_ofReal
  -- 远处
  have h3 : ∫⁻ ω, (∫⁻ y, {y : E3 | R < ‖y‖}.indicator (fun y => ENNReal.ofReal (|X ω y| * ww7 y)) y) ∂Q ≤ ENNReal.ofReal (C₂ * ∫ y : E3, (1 + ‖y‖) ^ (-(4 : ℝ))) := by
    rw [lintegral_lintegral_swap mf.aemeasurable, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hI4.const_mul _) (ae_of_all _ fun y => mul_nonneg hC₂ (Real.rpow_pos_of_pos (by positivity) _).le)]
    refine lintegral_mono fun y => ?_
    by_cases hy : R < ‖y‖
    · simp only [indicator_of_mem (show y ∈ {y : E3 | R < ‖y‖} from hy)]
      have hw := ww7_pos y
      have h0 : (0 : ℝ) < 1 + ‖y‖ := by positivity
      have m1 : Measurable fun ω => ENNReal.ofReal |X ω y| := (hmX.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
      calc _ = ∫⁻ ω, ENNReal.ofReal |X ω y| * ENNReal.ofReal (ww7 y) ∂Q := lintegral_congr fun ω => ENNReal.ofReal_mul (abs_nonneg _)
        _ = (∫⁻ ω, ENNReal.ofReal |X ω y| ∂Q) * ENNReal.ofReal (ww7 y) := lintegral_mul_const _ m1
        _ ≤ ENNReal.ofReal (C₂ * (1 + ‖y‖) ^ (3 : ℝ)) * ENNReal.ofReal (ww7 y) := mul_le_mul_left ((hfar y).trans (ENNReal.ofReal_le_ofReal (hC y hy))) _
        _ = _ := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hC₂ (Real.rpow_pos_of_pos h0 _).le), ww7, mul_assoc, ← Real.rpow_add h0]
            congr 3; norm_num
    · simp only [indicator_of_notMem (show y ∉ {y : E3 | R < ‖y‖} from hy), lintegral_zero]; exact bot_le
  have hw0 : 0 ≤ ∫ y, ww7 y := integral_nonneg fun y => (ww7_pos y).le
  have hI0 : 0 ≤ ∫ y : E3, (1 + ‖y‖) ^ (-(4 : ℝ)) := integral_nonneg fun y => (Real.rpow_pos_of_pos (by positivity) _).le
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (∫ y, ww7 y) + ENNReal.ofReal (∫ y, eta R y * (ww7 y * X ω y ^ 4)) + ∫⁻ y, {y : E3 | R < ‖y‖}.indicator (fun y => ENNReal.ofReal (|X ω y| * ww7 y)) y) ∂Q := lintegral_mono h2
    _ = ENNReal.ofReal (∫ y, ww7 y) + ∫⁻ ω, ENNReal.ofReal (∫ y, eta R y * (ww7 y * X ω y ^ 4)) ∂Q + ∫⁻ ω, (∫⁻ y, {y : E3 | R < ‖y‖}.indicator (fun y => ENNReal.ofReal (|X ω y| * ww7 y)) y) ∂Q := by
        have k3 : Measurable fun ω => ENNReal.ofReal (∫ y, ww7 y) + ENNReal.ofReal (∫ y, eta R y * (ww7 y * X ω y ^ 4)) := mN.const_add _
        rw [lintegral_add_left k3, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (∫ y, ww7 y) + ENNReal.ofReal B + ENNReal.ofReal (C₂ * ∫ y : E3, (1 + ‖y‖) ^ (-(4 : ℝ))) := add_le_add (add_le_add le_rfl hnear) h3
    _ = _ := by rw [← ENNReal.ofReal_add hw0 hB, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- 块内权的比较。 -/
lemma ww7_cmp {x : Blk} {y y' : E3} (hy : y ∈ cb x) (hy' : y' ∈ cb x) : ww7 y ≤ 2 ^ (7 : ℝ) * ww7 y' := by
  have h1 : ‖y' - y‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    obtain ⟨a1, a2⟩ := hy k; obtain ⟨b1, b2⟩ := hy' k
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have h2 : 1 + ‖y'‖ ≤ 2 * (1 + ‖y‖) := by
    have : ‖y'‖ ≤ ‖y' - y‖ + ‖y‖ := by simpa using norm_add_le (y' - y) y
    linarith [norm_nonneg y]
  have p1 : (0 : ℝ) < 1 + ‖y‖ := by positivity
  have p2 : (0 : ℝ) < 1 + ‖y'‖ := by positivity
  unfold ww7
  rw [Real.rpow_neg p1.le, Real.rpow_neg p2.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos p2 _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos p1 _), ← Real.mul_rpow (by positivity) (by positivity)]
  refine (Real.rpow_le_rpow p2.le h2 (by norm_num)).trans (le_of_eq ?_)
  rw [mul_comm]

/-- **近处的四次矩由每个单位块的能量控制。** -/
theorem near_sum {𝔤 : Measure Sm} {n₀ : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ p : Pos, (∀ i, |p i| ≤ n₀) → ∫⁻ φ, ENNReal.ofReal (e4 p φ) ∂𝔤 ≤ ENNReal.ofReal B) {R : ℝ} (hR : R + 1 ≤ n₀) :
    ∫⁻ φ : Sm, ENNReal.ofReal (∫ y, eta R y * (ww7 y * (φ : E3 → ℝ) y ^ 4)) ∂𝔤 ≤ ENNReal.ofReal (4 ^ (7 : ℝ) * B * ∫ y, ww7 y) := by
  set W : Blk → ℝ := fun x => 2 ^ (7 : ℝ) * ww7 fun k => x.pos k with hW
  have hW0 : ∀ x, 0 ≤ W x := fun x => mul_nonneg (by positivity) (ww7_pos _).le
  have hc : ∀ x : Blk, (fun k => (x.pos k : ℝ)) ∈ cb x := fun x k => by constructor <;> linarith
  have hd : (Bxk n₀ : Set Blk).Pairwise fun x x' => Disjoint (cb x) (cb x') := fun x hx x' hx' hne => by
    refine Set.disjoint_left.2 fun y hy hy' => hne (Blk.ext ((mem_Bxk.1 hx).1.trans (mem_Bxk.1 hx').1.symm) (funext fun k => ?_))
    obtain ⟨a1, a2⟩ := hy k; obtain ⟨b1, b2⟩ := hy' k
    have c1 : (x.pos k : ℝ) < x'.pos k + 1 := by linarith
    have c2 : (x'.pos k : ℝ) < x.pos k + 1 := by linarith
    have c1' : x.pos k < x'.pos k + 1 := by exact_mod_cast c1
    have c2' : x'.pos k < x.pos k + 1 := by exact_mod_cast c2
    omega
  have h1 : ∀ φ : Sm, ∫ y, eta R y * (ww7 y * (φ : E3 → ℝ) y ^ 4) ≤ ∑ x ∈ Bxk n₀, W x * e4 x.pos φ := fun φ => by
    have c1 : Continuous fun y => eta R y * (ww7 y * (φ : E3 → ℝ) y ^ 4) := (eta_cont R).mul (ww7_cont.mul ((sm_cont φ).pow 4))
    have e1 : ∫ y, eta R y * (ww7 y * (φ : E3 → ℝ) y ^ 4) = ∫ y in ⋃ x ∈ Bxk n₀, cb x, eta R y * (ww7 y * (φ : E3 → ℝ) y ^ 4) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      have h2 : R + 1 ≤ ‖y‖ := by
        by_contra h2
        obtain ⟨x, hx, hyx⟩ := Bxk_cov ((not_le.1 h2).le.trans hR)
        exact hy (Set.mem_iUnion₂.2 ⟨x, hx, hyx⟩)
      rw [eta_zero h2, zero_mul]
    rw [e1, integral_biUnion_finset _ (fun x _ => cb_meas x) hd fun x _ => ct_cb c1 x]
    refine Finset.sum_le_sum fun x hx => ?_
    have hx0 := (mem_Bxk.1 hx).1
    have e2 : e4 x.pos φ = ∫ y in cb x, (φ : E3 → ℝ) y ^ 4 := rfl
    rw [e2, ← integral_const_mul]
    refine setIntegral_mono_on (ct_cb c1 x) (ct_cb (((sm_cont φ).pow 4).const_mul _) x) (cb_meas x) fun y hy => ?_
    have h3 : 0 ≤ (φ : E3 → ℝ) y ^ 4 := by positivity
    have h4 := ww7_cmp hy (hc x)
    calc _ ≤ 1 * (ww7 y * (φ : E3 → ℝ) y ^ 4) := mul_le_mul_of_nonneg_right (eta_le R y) (mul_nonneg (ww7_pos y).le h3)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right h4 h3
  have h2 : ∑ x ∈ Bxk n₀, W x ≤ 4 ^ (7 : ℝ) * ∫ y, ww7 y := by
    have h3 : ∀ x ∈ Bxk n₀, W x ≤ 4 ^ (7 : ℝ) * ∫ y in cb x, ww7 y := fun x hx => by
      have hx0 := (mem_Bxk.1 hx).1
      have e : W x = ∫ _y in cb x, W x := by rw [integral_const]; simp
      rw [e, ← integral_const_mul]
      refine setIntegral_mono_on (integrable_const _) (ct_cb (ww7_cont.const_mul _) x) (cb_meas x) fun y hy => ?_
      have h4 := ww7_cmp (hc x) hy
      calc W x ≤ 2 ^ (7 : ℝ) * (2 ^ (7 : ℝ) * ww7 y) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum, ← integral_biUnion_finset _ (fun x _ => cb_meas x) hd fun x _ => ct_cb ww7_cont x]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral ww7_int (ae_of_all _ fun y => (ww7_pos y).le)) (by positivity)
  calc _ ≤ ∫⁻ φ, ∑ x ∈ Bxk n₀, ENNReal.ofReal (W x) * ENNReal.ofReal (e4 x.pos φ) ∂𝔤 := lintegral_mono fun φ => by
        refine (ENNReal.ofReal_le_ofReal (h1 φ)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hW0 x) (e4_nonneg _ _)]
        exact Finset.sum_congr rfl fun x _ => ENNReal.ofReal_mul (hW0 x)
    _ = ∑ x ∈ Bxk n₀, ENNReal.ofReal (W x) * ∫⁻ φ, ENNReal.ofReal (e4 x.pos φ) ∂𝔤 := by
        rw [lintegral_finsetSum _ fun x _ => ((e4_meas x.pos).ennreal_ofReal.const_mul _)]
        exact Finset.sum_congr rfl fun x _ => lintegral_const_mul _ (e4_meas x.pos).ennreal_ofReal
    _ ≤ ∑ x ∈ Bxk n₀, ENNReal.ofReal (W x) * ENNReal.ofReal B := Finset.sum_le_sum fun x hx => mul_le_mul_right (h x.pos (mem_Bxk.1 hx).2) _
    _ = ENNReal.ofReal ((∑ x ∈ Bxk n₀, W x) * B) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun x _ => hW0 x, ← ENNReal.ofReal_mul (Finset.sum_nonneg fun x _ => hW0 x)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h2 hB).trans (le_of_eq (by ring)))

end FC

end Flow

end ConformalPhi4
