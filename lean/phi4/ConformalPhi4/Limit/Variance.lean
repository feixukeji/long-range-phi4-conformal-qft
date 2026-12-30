import ConformalPhi4.Limit.Initial

/-! 联合极限中的高斯因子。紫外用频带质量，红外用点态界。
两个几何尾的系数只用 ‖f‖₁ 和 ‖f‖∞。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume

variable (D : DCutoff) {Δ a b c M T : ℝ} (hd : 1 ≤ 2*Δ)
  (ha : 0 < a) (hab : a ≤ b) {f : Test}

def quad (f : Test) :=
  ∫ x, (raw f : E3 → ℝ) x * (smear D hd ha hab f : E3 → ℝ) x

lemma quad_integrable (hf : HasCompactSupport f) :
    Integrable (fun x => (raw f : E3 → ℝ) x * (smear D hd ha hab f : E3 → ℝ) x) :=
  ((sm_cont _).mul (sm_cont _)).integrable_of_hasCompactSupport (HasCompactSupport.mul_right
    (raw_compact hf))

lemma quad_add (hbc : b ≤ c) (hf : HasCompactSupport f) :
    quad D hd ha hab f + quad D hd (ha.trans_le hab) hbc f =
      quad D hd ha (hab.trans hbc) f := by
  unfold quad
  rw [← integral_add (quad_integrable D hd ha hab hf)
    (quad_integrable D hd (ha.trans_le hab) hbc hf),← smear_add D hd ha hab hbc]
  exact integral_congr_ae (Eventually.of_forall fun _ => (mul_add _ _ _).symm)

lemma quad_le (hf : HasCompactSupport f) (ht : mass (f ∘ euclid) ≤ T)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, |(smear D hd ha hab f : E3 → ℝ) x| ≤ K) :
    |quad D hd ha hab f| ≤ T * K := by
  have hi := ((sm_cont _).integrable_of_hasCompactSupport (μ := volume) (raw_compact hf)).abs
  unfold quad
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (f := fun x => (raw f : E3 → ℝ) x * (smear D hd ha hab f : E3 → ℝ) x) (hi.mul_const K) (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right ht hK

lemma quad_high (hΔ : 2*Δ ≤ 3/2) (hf : HasCompactSupport f) (ht : mass (f ∘ euclid) ≤ T)
    (hm : ∀ x, |f x| ≤ M) :
    |quad D hd ha hab f| ≤ T * (D.massD [] * a^(2*Δ-3) * M) := by
  have hp := (abs_nonneg _).trans (hm 0)
  have hq := D.massD_nonneg []
  exact quad_le D hd ha hab hf ht (by positivity)
    (smear_bound D hd ha hab hΔ [] hp (fun x => hm (euclid x)))

lemma quad_low (hf : HasCompactSupport f) (ht : mass (f ∘ euclid) ≤ T) :
    |quad D hd ha hab f| ≤ T * (b^(2*Δ) * D.supD [] * T) := by
  have hb := ha.trans_le hab
  have ht' : 0 ≤ T := (integral_nonneg (fun _ => abs_nonneg _)).trans ht
  have hq := D.supD_nonneg []
  have hs (x) : |(slice D hd ha hab : E3 → ℝ) x| ≤ b^(2*Δ) * D.supD [] := by
    rw [slice,scl_apply,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hb _)]
    exact mul_le_mul_of_nonneg_left
      (D.shell_bound hd (by positivity) (inv_le_one_of_one_le₀ ((one_le_div ha).mpr hab)) [] _) (by positivity)
  exact quad_le D hd ha hab hf ht (by positivity) fun _ =>
    (cvl_bd' (slice_compact D hd ha hab) (raw_compact hf) hs).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))

variable {L : ℕ} (hl : 1 < (L:ℝ))

def uvQ (n : ℕ) (f : Test) := quad D hd zero_lt_one (one_le_pow₀ hl.le (n := n)) f
def irQ (m : ℕ) (f : Test) :=
  quad D hd (inv_pos.mpr (pow_pos (zero_lt_one.trans hl) m))
    (inv_le_one_of_one_le₀ (one_le_pow₀ hl.le)) f

lemma variance_split (hf : HasCompactSupport f) (n m : ℕ) :
    variance D Δ L n m f = irQ D hd hl m f + uvQ D hd hl n f := by
  unfold irQ uvQ
  rw [quad_add _ _ _ _ _ hf,quad,← int_R3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smear_eq]
  rfl

include hd hl
theorem variance_bound (hΔ : 2*Δ ≤ 3/2) (hf : HasCompactSupport f)
    (ht : mass (f ∘ euclid) ≤ T) (hm : ∀ x, |f x| ≤ M) (n m : ℕ) :
    |variance D Δ L n m f| ≤ T * (D.supD [] * T) + T * (D.massD [] * M) := by
  rw [variance_split D hd hl hf]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold irQ
    simpa only [Real.one_rpow,one_mul] using quad_low D hd
      (inv_pos.mpr (pow_pos (zero_lt_one.trans hl) m))
      (inv_le_one_of_one_le₀ (one_le_pow₀ hl.le)) hf ht
  · unfold uvQ
    simpa only [Real.one_rpow,mul_one] using quad_high D hd zero_lt_one
      (one_le_pow₀ hl.le (n := n)) hΔ hf ht hm

lemma uv_step (hΔ : 2*Δ ≤ 3/2) (hf : HasCompactSupport f)
    (ht : mass (f ∘ euclid) ≤ T) (hm : ∀ x, |f x| ≤ M) (n : ℕ) :
    dist (uvQ D hd hl n f) (uvQ D hd hl (n+1) f) ≤
      T * D.massD [] * M * ((L:ℝ)^(2*Δ-3))^n := by
  have h := zero_lt_one.trans hl
  have hp := pow_le_pow_right₀ hl.le (Nat.le_succ n)
  rw [Real.dist_eq,abs_sub_comm,uvQ,uvQ,
    ← quad_add D hd zero_lt_one (one_le_pow₀ hl.le) hp hf,add_sub_cancel_left]
  refine (quad_high D hd (pow_pos h n) hp hΔ hf ht hm).trans_eq ?_
  rw [← Real.rpow_natCast_mul h.le,mul_comm (n:ℝ),Real.rpow_mul_natCast h.le]
  ring

lemma ir_step (hf : HasCompactSupport f) (ht : mass (f ∘ euclid) ≤ T) (m : ℕ) :
    dist (irQ D hd hl m f) (irQ D hd hl (m+1) f) ≤
      T * D.supD [] * T * ((L:ℝ)^(-(2*Δ)))^m := by
  have h := zero_lt_one.trans hl
  have hp := one_div_le_one_div_of_le (pow_pos h m) (pow_le_pow_right₀ hl.le (Nat.le_succ m))
  simp only [one_div] at hp
  rw [Real.dist_eq,abs_sub_comm,irQ,irQ,
    ← quad_add D hd (inv_pos.mpr (pow_pos h _)) hp
      (inv_le_one_of_one_le₀ (one_le_pow₀ hl.le)) hf,add_sub_cancel_right]
  refine (quad_low D hd (inv_pos.mpr (pow_pos h _)) hp hf ht).trans_eq ?_
  rw [Real.inv_rpow (pow_pos h m).le,← Real.rpow_neg (pow_pos h m).le,
    ← Real.rpow_natCast_mul h.le,mul_comm (m:ℝ),Real.rpow_mul_natCast h.le]
  ring

/-- 误差界也适用于每个公共半范数球，极限与上界 M,T 的选择无关。 -/
theorem variance_joint (hΔ : 2*Δ ≤ 3/2) (hf : HasCompactSupport f)
    (ht : mass (f ∘ euclid) ≤ T) (hm : ∀ x, |f x| ≤ M) :
    let u := (L:ℝ)^(2*Δ-3)
    let v := (L:ℝ)^(-(2*Δ))
    ∃ z : ℝ, Tendsto (fun k : ℕ × ℕ => variance D Δ L k.1 k.2 f) atTop (𝓝 z) ∧
      ∀ n m, |variance D Δ L n m f - z| ≤ T * D.massD [] * M * u^n / (1-u) +
        T * D.supD [] * T * v^m / (1-v) := by
  intro u v
  have hu : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl (by linarith)
  have hv : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl (by linarith)
  have U := uv_step D hd hl hΔ hf ht hm
  have V := ir_step D hd hl hf ht
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hu U)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hv V)
  refine ⟨y+x,?_,fun n m => ?_⟩
  · simp_rw [variance_split D hd hl hf]
    exact (hy.comp (tendsto_atTop.2 fun i => (eventually_ge_atTop ((i,i) : ℕ × ℕ)).mono
      fun _ h => h.2)).add (hx.comp (tendsto_atTop.2 fun i =>
        (eventually_ge_atTop ((i,i) : ℕ × ℕ)).mono fun _ h => h.1))
  · rw [variance_split D hd hl hf,add_sub_add_comm,add_comm (irQ _ _ _ _ _ - _)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← Real.dist_eq]; exact dist_le_of_le_geometric_of_tendsto _ _ hu U hx _
    · rw [← Real.dist_eq]; exact dist_le_of_le_geometric_of_tendsto _ _ hv V hy _

end
end ConformalPhi4.Limit
