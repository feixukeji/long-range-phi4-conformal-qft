import ConformalPhi4.UV.Local

/-! 二进分解只需在紧支检验函数上证明。全部余项支在同一紧集上，
故固定 a 的零阶界足以消去余项，无须它对 a 一致。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV
open DCutoff Limit
open SchwartzSep (P)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {f : Test} {R : ℝ} {N K : ℕ} {φ : Field R3}

lemma spread {u : Sm} (hu : ∀ x, R < ‖euclid x‖ → (u : E3 → ℝ) x = 0)
    (i : ℕ) (x : E3) (hx : R+(1/2:ℝ)^i < ‖euclid x‖) :
    (cvl (dyadic i) u : E3 → ℝ) x = 0 := by
  rw [cvl_apply (dyadic_cs i)]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_cases hy : (dyadic i : E3 → ℝ) y = 0
  · simp [hy]
  have he : R < ‖euclid (x-y)‖ := by
    rw [map_sub]
    linarith [norm_sub_norm_le (euclid x) (euclid y),dyadic_support i hy]
  rw [hu _ he,mul_zero]; rfl

lemma residual_support (h : ∀ x, R < ‖x‖ → f x = 0) (i : ℕ) :
    ∀ x, R+2-2*(1/2:ℝ)^i < ‖euclid x‖ → (residual f i : E3 → ℝ) x = 0 := by
  induction i with
  | zero =>
    intro x hx
    exact h (euclid x) (by linarith [show (1/2:ℝ)^0 = 1 by simp])
  | succ i ih =>
    intro x hx
    rw [pow_succ] at hx
    rw [Limit.residual]
    change (residual f i : E3 → ℝ) x - (cvl _ _ : E3 → ℝ) x = 0
    rw [ih x (by linarith [show (0:ℝ) ≤ (1/2:ℝ)^i by positivity]),
      spread ih i x (by linarith),sub_zero]

lemma compact_support_of_bound {u : Sm} (hu : ∀ x, R < ‖euclid x‖ → (u : E3 → ℝ) x = 0) :
    Cs u := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => hu x ?_
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  exact hx.trans_le (toLp_ge x)

def costSum (φ : Field R3) (j : ℕ) :=
  ∑ i ∈ Finset.range j, dCoeff i * avg4 (localAt i φ)

lemma local_bound (hi : ∀ i, Integrable (fun y => |localAt i φ y| * wt4 y))
    (i : ℕ) (f : Test) : |∫ y, localAt i φ y * (residual f i : E3 → ℝ) y| ≤
      dCoeff i * avg4 (localAt i φ) * P R3 16 f := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi i).const_mul (dCoeff i * P R3 16 f))
    (ae_of_all _ fun y => ?_)).trans_eq (by rw [integral_const_mul]; unfold avg4; ring)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (residual_bound f i y) (abs_nonneg _)).trans_eq (by ring)

lemma good_on_compact (hφ : φ ∈ goodFields N)
    (hi : ∀ i, Integrable (fun y => |localAt i φ y| * wt4 y))
    (hk : ∀ j, costSum φ j ≤ K) (hf : HasCompactSupport f) :
    |φ f| ≤ K * P R3 16 f := by
  obtain ⟨r,hr⟩ := hf.isBounded.subset_closedBall (0 : R3)
  let R := |r|
  have hR : 0 ≤ R := abs_nonneg _
  have h (x) (hx : R < ‖x‖) : f x = 0 := by
    by_contra hn
    exact not_lt.mpr (((mem_closedBall_zero_iff.mp (hr (subset_tsupport _ hn))).trans
      (le_abs_self r))) hx
  have cs (i) := compact_support_of_bound (residual_support h i)
  let F (i) := sch _ (cs i)
  have hs (j : ℕ) :
      |φ f| ≤ |φ (F j)| + costSum φ j * P R3 16 f := by
    induction j with
    | zero =>
      have he : F 0 = f := by ext x; rfl
      simp [costSum,he]
    | succ j ih =>
      have hc := compact_support_of_bound (spread (residual_support h j) j)
      have he : F (j+1) = F j - sch _ hc := by
        ext x
        unfold F
        simp only [sch_apply,sub_apply,Limit.residual]
        rfl
      have eq : costSum φ (j+1) = costSum φ j + dCoeff j * avg4 (localAt j φ) :=
        Finset.sum_range_succ _ _
      rw [he,map_sub,eq,add_mul,hφ.2 j _ (cs j) hc]
      refine ih.trans ?_
      have ht := local_bound hi j f
      linarith only [ht,abs_sub_abs_le_abs_sub (φ (F j))
        (∫ y, localAt j φ y * (residual f j : E3 → ℝ) y)]
  have hp := apply_nonneg (P R3 16) f
  let A := (1 + (R+2)) ^ (7:ℝ)
  have ha : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have h₁ (i : ℕ) (x : R3) :
      |F i x| ≤ dCoeff i * P R3 16 f * A * (1+‖x‖)^(-(7:ℝ)) := by
    have hd := dCoeff_pos i
    by_cases hxr : R+2 < ‖x‖
    · have he := residual_support h i (WithLp.ofLp x)
        (show R+2-2*(1/2:ℝ)^i < ‖x‖ by linarith [show 0 < (1/2:ℝ)^i by positivity])
      change |(residual f i : E3 → ℝ) (WithLp.ofLp x)| ≤ _
      rw [he,abs_zero]; positivity
    have hw : wt4 (WithLp.ofLp x) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num)
    have hh : 1 ≤ A * (1+‖x‖)^(-(7:ℝ)) := by
      rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos (by positivity) _)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    rw [mul_assoc (dCoeff i * _)]
    exact (residual_bound f i (WithLp.ofLp x)).trans
      (mul_le_mul_of_nonneg_left (hw.trans hh) (by positivity))
  have h₂ : Tendsto (fun i => N * (dCoeff i * P R3 16 f * A) + K * P R3 16 f)
      atTop (𝓝 ((K:ℝ) * P R3 16 f)) := by
    simpa using ((((dCoeff_zero.mul_const (P R3 16 f)).mul_const A).const_mul (N:ℝ)).add_const
      ((K:ℝ) * P R3 16 f))
  refine ge_of_tendsto h₂ (Eventually.of_forall fun j => (hs j).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_right (hk j) hp)))
  exact hφ.1 _ _ (by have := dCoeff_pos j; positivity) (h₁ j)

theorem good_kk (hφ : φ ∈ goodFields N)
    (hi : ∀ i, Integrable (fun y => |localAt i φ y| * wt4 y))
    (hk : ∀ j, costSum φ j ≤ K) : φ ∈ FieldBorel.KK R3 16 K := by
  have hc : IsClosed {f : Test | |φ f| ≤ K * P R3 16 f} :=
    isClosed_le (φ : Test →L[ℝ] ℝ).continuous.abs
      (continuous_const.mul (WeakConv.P_cont _))
  exact fun f => closure_minimal (fun _ hf => good_on_compact hφ hi hk hf) hc (cs_dense f)

end
end ConformalPhi4.Flow.FC.UV
