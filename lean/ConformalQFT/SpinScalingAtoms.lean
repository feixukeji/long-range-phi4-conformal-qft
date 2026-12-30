import ConformalQFT.SpinField
import ConformalPhi4.Limit.CompactBound

/-! Dyadic control of finite atomic distributions. At fixed finite support the
residual is a finite sum tending to zero, with no uniform estimate in the
support size needed. -/

open MeasureTheory ConformalPhi4 Filter Topology
namespace ConformalQFT.Lattice.SpinScaling
open ConformalPhi4.Flow ConformalPhi4.Flow.FC ConformalPhi4.Flow.FC.DCutoff
open ConformalPhi4.Limit SchwartzSep
noncomputable section

variable (E : Finset Site) (v : Site → R3) (a : Site → ℝ)

def atoms : Config := by
  change Test →L[ℝ] ℝ
  refine ⟨{ toFun := fun f : Test => ∑ z ∈ E, a z * f (v z)
            map_add' := ?_
            map_smul' := ?_ }, ?_⟩
  · intro f g
    simp only [add_apply, mul_add, Finset.sum_add_distrib]
  · intro c f
    simp only [smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · exact continuous_finsetSum E fun z _ => continuous_const.mul
      ((SchwartzMap.toBoundedContinuousFunctionCLM ℝ R3 ℝ).continuous.eval_const (v z))

lemma atoms_apply (f : Test) : atoms E v a f = ∑ z ∈ E, a z * f (v z) := rfl

def cost (φ : Config) (j : ℕ) := ∑ i ∈ Finset.range j, dCoeff i * avg4 (localAt i φ)

lemma cost_eq (φ : Config) (j : ℕ) : cost φ j = decompCost j φ (fun _ => 0) := by
  simp [cost, decompCost, avg4]

lemma cost_mono (φ : Config) : Monotone (cost φ) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    (fun l _ _ => mul_nonneg (dCoeff_pos l).le (avg4_pos _))

private def rem (f : Test) (i : ℕ) : ℝ :=
  ∑ z ∈ E, a z * (residual f i : E3 → ℝ) (WithLp.ofLp (v z))

set_option maxRecDepth 6000 in
private lemma rem_limit (f : Test) : Tendsto (rem E v a f) atTop (𝓝 0) := by
  have ht (z : Site) : Tendsto
      (fun i => a z * (residual f i : E3 → ℝ) (WithLp.ofLp (v z))) atTop (𝓝 0) := by
    have h : Tendsto (fun i => (residual f i : E3 → ℝ) (WithLp.ofLp (v z))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i => residual_bound f i (WithLp.ofLp (v z))) ?_
      simpa only [zero_mul] using
        (dCoeff_zero.mul_const (P R3 16 f)).mul_const (wt4 (WithLp.ofLp (v z)))
    simpa only [mul_zero] using h.const_mul (a z)
  unfold rem
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum E (fun z _ => ht z)

private lemma rem_step (f : Test) (i : ℕ) :
    rem E v a f (i+1) = rem E v a f i -
      ∫ y, localAt i (atoms E v a) y * (residual f i : E3 → ℝ) y := by
  let u : E3 → ℝ := residual f i
  let k : E3 → ℝ := dyadic i
  let w (z : Site) : E3 := WithLp.ofLp (v z)
  let F (z : Site) (y : E3) := a z * (k (w z - y) * u y)
  have hi (z) : Integrable (F z) := by
    refine Integrable.const_mul ?_ _
    have hk : HasCompactSupport (fun y => k (w z - y)) :=
      (dyadic_cs i).comp_homeomorph (Homeomorph.subLeft (w z))
    exact (((sm_cont (dyadic i)).comp (continuous_const.sub continuous_id)).mul
      (sm_cont (residual f i))).integrable_of_hasCompactSupport hk.mul_right
  have he (y : E3) : localAt i (atoms E v a) y * u y = ∑ z ∈ E, F z y := by
    rw [localAt, atoms_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Smear.tr_apply, mul_assoc]
    rfl
  change _ = _ - ∫ y, localAt i (atoms E v a) y * u y
  simp_rw [he]
  rw [integral_finsetSum E (fun z _ => hi z), rem, rem, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold F
  rw [integral_const_mul, Limit.residual]
  change a z * (u (w z) - (cvl (dyadic i) (residual f i) : E3 → ℝ) (w z)) = _
  rw [mul_sub, cvl_apply' (dyadic_cs i)]

private lemma local_bounded (i : ℕ) : ∃ C, ∀ y, |localAt i (atoms E v a) y| ≤ C := by
  refine ⟨∑ z ∈ E, |a z| * SchwartzMap.seminorm ℝ 0 0 (dTest i), fun y => ?_⟩
  rw [localAt, atoms_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [Smear.tr_apply, abs_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ (dTest i) (v z - euclid y))
    (abs_nonneg _)

set_option maxRecDepth 6000 in
theorem atoms_bound {N : ℝ} (h : ∀ j, cost (atoms E v a) j ≤ N) (f : Test) :
    |atoms E v a f| ≤ N * P R3 16 f := by
  let φ := atoms E v a
  have hstep (j : ℕ) : |φ f| ≤ |rem E v a f j| + cost φ j * P R3 16 f := by
    induction j with
    | zero =>
      simp only [cost, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero]
      exact le_of_eq rfl
    | succ i ih =>
      obtain ⟨C,hC⟩ := local_bounded E v a i
      have hc : Continuous (localAt i φ) := (Smear.fv_cont (dTest i) φ).comp euclid.continuous
      have hb := residual_pair hc hC f i
      rw [rem_step, cost, Finset.sum_range_succ, add_mul]
      unfold cost at ih
      refine ih.trans ?_
      linarith only [hb, abs_sub_abs_le_abs_sub (rem E v a f i)
        (∫ y, localAt i φ y * (residual f i : E3 → ℝ) y)]
  have ht := (rem_limit E v a f).abs.add_const (N * P R3 16 f)
  rw [abs_zero, zero_add] at ht
  exact ge_of_tendsto' ht fun i => (hstep i).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (h i) (apply_nonneg _ _)) _)

end
end ConformalQFT.Lattice.SpinScaling
