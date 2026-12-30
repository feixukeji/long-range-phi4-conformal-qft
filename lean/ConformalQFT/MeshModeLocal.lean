import ConformalQFT.MeshCardinal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

/-! Differentiation of the locally finite cardinal interpolant, and its
exact action on powers centered at the point of evaluation. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology
open scoped SchwartzMap ContDiff

noncomputable def plane (p x : ℝ) : ℂ := Complex.exp (↑(p*x) * Complex.I)

noncomputable def mode (K : 𝓢(ℝ,ℝ)) (d p x : ℝ) : ℂ :=
  ∑' z : ℤ, (K (x/d-z) : ℂ) * plane p (d*z)

namespace Mode
noncomputable section

variable {K : 𝓢(ℝ,ℝ)} {d : ℝ}

def stencil (u : ℝ) := Finset.Icc (⌊u⌋ - 13) (⌊u⌋ + 13)

lemma stencil_card (u : ℝ) : (stencil u).card = 27 := by
  rw [stencil, Int.card_Icc]; omega

lemma stencil_dist (hd : 0 < d) {x : ℝ} {z : ℤ} (hz : z ∈ stencil (x/d)) :
    |d*z-x| ≤ 14*d := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hz
  have h₁ : (⌊x/d⌋:ℝ) - 13 ≤ z := by exact_mod_cast hl
  have h₂ : (z:ℝ) ≤ (⌊x/d⌋:ℝ) + 13 := by exact_mod_cast hu
  have h : |(z:ℝ) - x/d| ≤ 14 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x/d), Int.lt_floor_add_one (x/d)]
  rw [show d*z-x = ((z:ℝ)-x/d)*d by field_simp, abs_mul, abs_of_pos hd]
  exact mul_le_mul_of_nonneg_right h hd.le

private lemma local_support (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (d x : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ z : ℤ, z ∉ stencil (x/d) → K (y/d-z) = 0 := by
  have h : Continuous (fun y : ℝ => y/d) := continuous_id.div_const _
  filter_upwards [(h.tendsto x).eventually (Metric.ball_mem_nhds (x/d) one_pos)] with y hy z hz
  rw [Real.dist_eq, abs_lt] at hy
  apply hs
  by_contra! hlt
  rw [abs_lt] at hlt
  refine hz (Finset.mem_Icc.mpr ⟨?_,?_⟩)
  · exact_mod_cast (show (⌊x/d⌋:ℝ)-13 ≤ z by linarith [Int.floor_le (x/d)])
  · exact_mod_cast (show (z:ℝ) ≤ (⌊x/d⌋:ℝ)+13 by linarith [Int.lt_floor_add_one (x/d)])

private lemma local_mode (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (d p x : ℝ) :
    mode K d p =ᶠ[𝓝 x] fun y => ∑ z ∈ stencil (x/d), K (y/d-z) • plane p (d*z) := by
  filter_upwards [local_support hs d x] with y hy
  rw [mode, tsum_eq_sum (s := stencil (x/d))]
  · exact Finset.sum_congr rfl fun _ _ => (Complex.real_smul ..).symm
  · exact fun z hz => by rw [hy z hz, Complex.ofReal_zero, zero_mul]

private lemma smooth_coeff (K : 𝓢(ℝ,ℝ)) (d : ℝ) (z : ℤ) (n : ℕ∞) :
    ContDiff ℝ n (fun y : ℝ => K (y/d-z)) :=
  (K.smooth n).comp ((contDiff_id.div_const d).sub contDiff_const)

lemma smooth_mode (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (d p : ℝ) :
    ContDiff ℝ ∞ (mode K d p) := by
  refine contDiff_iff_contDiffAt.mpr fun x =>
    ContDiffAt.congr_of_eventuallyEq ?_ (local_mode hs d p x)
  exact (ContDiff.sum fun z _ => (smooth_coeff K d z ⊤).smul contDiff_const).contDiffAt

def weight (K : 𝓢(ℝ,ℝ)) (d x : ℝ) (n : ℕ) (z : ℤ) :=
  iteratedDeriv n (fun y : ℝ => K (y/d-z)) x

lemma weight_bound (K : 𝓢(ℝ,ℝ)) (hd : 0 < d) (x : ℝ) (n : ℕ) (z : ℤ) :
    |weight K d x n z| ≤ d⁻¹^n * SchwartzMap.seminorm ℝ 0 n K := by
  have hc : ContDiff ℝ n (fun y : ℝ => K (y-z)) :=
    (K.smooth n).comp (contDiff_id.sub contDiff_const)
  have h := congrFun (iteratedDeriv_comp_const_mul hc d⁻¹) x
  rw [iteratedDeriv_comp_sub_const n K (z:ℝ)] at h
  have hb := SchwartzMap.le_seminorm' ℝ 0 n K (d⁻¹*x-z)
  rw [pow_zero, one_mul, Real.norm_eq_abs] at hb
  unfold weight
  simp only [div_eq_inv_mul]
  rw [h, abs_mul, abs_of_pos (by positivity : 0 < d⁻¹^n)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma mode_deriv (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (d p x : ℝ) (n : ℕ) :
    iteratedDeriv n (mode K d p) x =
      ∑ z ∈ stencil (x/d), (weight K d x n z : ℂ) * plane p (d*z) := by
  rw [(local_mode hs d p x).iteratedDeriv_eq n,
    iteratedDeriv_fun_sum (f := fun (z : ℤ) y => K (y/d-(z:ℝ)) • plane p (d*z))
      (fun z _ => ((smooth_coeff K d z n).smul contDiff_const).contDiffAt)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [iteratedDeriv_smul_const (smooth_coeff K d z n).contDiffAt, Complex.real_smul]
  rfl

private lemma centered (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hd : 0 < d) (x : ℝ) {j : ℕ} (hj : j ≤ 20) :
    (fun y : ℝ => ∑ z ∈ stencil (x/d), K (y/d-z) * (d*z-x)^j) =ᶠ[𝓝 x]
      fun y => (y-x)^j := by
  filter_upwards [local_support hs d x] with y hy
  have hpow (k : ℕ) (hk : k ≤ j) :
      ∑ z ∈ stencil (x/d), K (y/d-z) * (d*z)^k = y^k := by
    have he := (hr k (hk.trans hj) (y/d)).tsum_eq
    rw [tsum_eq_sum (s := stencil (x/d)) (fun z hz => by rw [hy z hz, zero_mul])] at he
    calc
      _ = d^k * ∑ z ∈ stencil (x/d), K (y/d-z) * (z:ℝ)^k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [mul_pow, mul_left_comm]
      _ = _ := by rw [he, ← mul_pow, mul_div_cancel₀ _ hd.ne']
  simp only [sub_eq_add_neg, add_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range_succ_iff.mp hk
  rw [← hpow k hk', Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by simp only [sub_eq_add_neg]; ring

/-- The differentiated weights annihilate all lower centered moments, and
give `n!` in degree `n`. -/
lemma weight_moment (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hd : 0 < d) (x : ℝ) (n : ℕ) {j : ℕ} (hj : j ≤ 20) :
    ∑ z ∈ stencil (x/d), weight K d x n z * (d*z-x)^j =
      if n = j then (j.factorial:ℝ) else 0 := by
  have h := (centered hs hr hd x hj).iteratedDeriv_eq n
  rw [iteratedDeriv_fun_sum (f := fun (z : ℤ) y => K (y/d-(z:ℝ)) * (d*z-x)^j)
      (fun z _ => ((smooth_coeff K d z n).mul contDiff_const).contDiffAt),
    iteratedDeriv_comp_sub_const n (fun t : ℝ => t^j) x] at h
  simpa only [weight, iteratedDeriv_mul_const_field, sub_self, iteratedDeriv_fun_pow_zero,
    apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_zero] using h

end
end Mode
end ConformalQFT.Lattice.Mesh
