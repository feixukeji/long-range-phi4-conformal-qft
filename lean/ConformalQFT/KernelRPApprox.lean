import ConformalQFT.KernelRPMesh

/-! Tensor products of the one-point partitions interpolate positive-time
kernels. Their values converge pointwise and retain every polynomial decay bound. -/

open ConformalPhi4 MeasureTheory Filter Topology
namespace ConformalQFT.KernelRP
noncomputable section

variable {n k : ℕ}

def tensor (f : Fin n → SideTest) (x : Fin n → R3) : ℝ := ∏ i, (f i).val (x i)

namespace Mesh
variable (M : Mesh k)

def point (p : Fin n → Fin M.size) := M.node ∘ p

def tests (p : Fin n → Fin M.size) := M.b ∘ p

def weight (p : Fin n → Fin M.size) (x : Fin n → R3) := tensor (M.tests p) x

lemma weight_nn (p : Fin n → Fin M.size) (x : Fin n → R3) : 0 ≤ M.weight p x :=
  Finset.prod_nonneg (s := Finset.univ) fun i _ => M.nonneg (p i) (x i)

lemma weight_sum (x : Fin n → R3) :
    ∑ p, M.weight p x = ∏ i, ∑ j, (M.b j).val (x i) :=
  (Fintype.prod_sum (fun i j => (M.b j).val (x i))).symm

lemma weight_le (x : Fin n → R3) : ∑ p, M.weight p x ≤ 1 := by
  rw [M.weight_sum]
  exact Finset.prod_le_one (fun i _ => Finset.sum_nonneg fun j _ => M.nonneg j (x i))
    (fun i _ => M.sum_le (x i))

lemma coordinates (p : Fin n → Fin M.size) (x : Fin n → R3) (hp : M.weight p x ≠ 0)
    (i : Fin n) : (M.b (p i)).val (x i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp (show ∏ j, (M.b (p j)).val (x j) ≠ 0 from hp) i
    (Finset.mem_univ i)

lemma weight_near (p : Fin n → Fin M.size) (x : Fin n → R3) (hp : M.weight p x ≠ 0) :
    dist (M.point p) x ≤ radius k :=
  (dist_pi_le_iff (radius_pos _).le).mpr fun i => M.near _ _ (M.coordinates p x hp i)

lemma weight_side (p : Fin n → Fin M.size) (x : Fin n → R3) (hp : M.weight p x ≠ 0) :
    positiveTimes x := fun i => (Plane.time_side _).mp
      ((M.b (p i)).property.2 (subset_tsupport _ (M.coordinates p x hp i)))

def approx (f : Kernel n) (x : Fin n → R3) : ℂ :=
  ∑ p, f (M.point p) * (M.weight p x : ℂ)

private lemma sum_le_of_near (a : (Fin n → R3) → ℂ) (x : Fin n → R3) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ y, dist y x ≤ radius k → ‖a y‖ ≤ C) :
    ‖∑ p, a (M.point p) * (M.weight p x : ℂ)‖ ≤ C := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p, C * M.weight p x := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (M.weight_nn p x)]
      by_cases hp : M.weight p x = 0
      · simp [hp]
      exact mul_le_mul_of_nonneg_right (ha _ (M.weight_near p x hp)) (M.weight_nn p x)
    _ ≤ C := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hC (M.weight_le x)

lemma approx_zero (f : Kernel n) (x : Fin n → R3) (hx : ¬positiveTimes x) :
    M.approx f x = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  have h : M.weight p x = 0 := by_contra fun hp => hx (M.weight_side p x hp)
  simp [h]

lemma approx_le (f : Kernel n) (x : Fin n → R3) (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ y, (1 + ‖y‖)^d * ‖f y‖ ≤ C) :
    (1 + ‖x‖)^d * ‖M.approx f x‖ ≤ 2^d * C := by
  rw [← le_div_iff₀' (by positivity)]
  refine M.sum_le_of_near f x (by positivity) fun y hy => ?_
  rw [le_div_iff₀' (by positivity)]
  have hxy : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by
    rw [dist_comm] at hy
    linarith [norm_le_norm_add_const_of_dist_le (hy.trans (radius_le k)), norm_nonneg y]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxy d)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf _) (by positivity)

end Mesh

theorem approx_limit (f : Kernel n) (hf : ∀ x, ¬positiveTimes x → f x = 0)
    (x : Fin n → R3) : Tendsto (fun k => (mesh k).approx f x) atTop (𝓝 (f x)) := by
  by_cases hx : positiveTimes x
  · have hs : ∀ᶠ k in atTop, ∑ p, (mesh k).weight p x = 1 := by
      have h : ∀ᶠ k in atTop, ∀ i, x i ∈ core k :=
        eventually_all.mpr fun i => eventually_core _ (hx i)
      filter_upwards [h] with k hk
      rw [(mesh k).weight_sum]
      exact Finset.prod_eq_one fun i _ => (mesh k).sum_eq _ (hk i)
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := x))
      (ε/2) (half_pos hε)
    filter_upwards [hs, radius_limit.eventually (gt_mem_nhds hδ)] with k hk hr
    have h := (mesh k).sum_le_of_near (fun y => f y - f x) x (half_pos hε).le fun y hy =>
      by rw [← dist_eq_norm]; exact (hd (hy.trans_lt hr)).le
    rw [dist_eq_norm]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, hk,
      Complex.ofReal_one, mul_one] at h
    exact h.trans_lt (half_lt_self hε)
  · rw [hf x hx]
    exact tendsto_const_nhds.congr fun k => ((mesh k).approx_zero f x hx).symm

theorem approx_bound (f : Kernel n) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, (1 + ‖x‖)^d * ‖(mesh k).approx f x‖ ≤ C := by
  let p := (Finset.Iic (d, (0 : ℕ))).sup (schwartzSeminormFamily ℂ (Fin n → R3) ℂ)
  have hp := apply_nonneg p f
  refine ⟨2^d * (2^d * p f), by positivity, fun k x =>
    (mesh k).approx_le f x d (by positivity) fun y => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
    (m := (d,0)) (k := d) (n := 0) le_rfl le_rfl f y
  rw [norm_iteratedFDeriv_zero] at h
  exact h

end
end ConformalQFT.KernelRP
