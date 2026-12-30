import ConformalQFT.ShellDecay
import ConformalQFT.ShellContinuum
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Decay of the continuum profile and a weighted mean value estimate
for the square of the cutoff. -/

namespace ConformalQFT.Lattice.Shell
open Set MeasureTheory ConformalPhi4
open scoped SchwartzMap

private lemma weighted_schwartz (G : 𝓢(ℝ,ℝ)) (m n : ℕ) :
    ∃ C > (0:ℝ), ∀ r ≥ (0:ℝ), ∀ t ≥ (0:ℝ), ∀ x : ℝ, r ≤ 2*x → t ≤ x →
      ‖G x‖ * ((1+r)^m * (1+t^2)^n) ≤ C := by
  let k := m + 2*n
  let B := 2 ^ k * (Finset.Iic (k, 0)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) G
  refine ⟨2^m * (|B|+1), by positivity, fun r hr t ht x hrx htx => ?_⟩
  have hx := ht.trans htx
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,0))
    (k := k) (n := 0) le_rfl le_rfl G x
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hx] at h
  have hw : (1+r)^m * (1+t^2)^n ≤ 2^m * (1+x)^k := by
    rw [show k = m + 2*n from rfl, pow_add, pow_mul, ← mul_assoc, ← mul_pow]
    have h₁ : 1 + r ≤ 2 * (1+x) := by linarith
    have h₂ : 1 + t^2 ≤ (1+x)^2 := by nlinarith
    gcongr
  refine (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans ?_
  rw [mul_left_comm, mul_comm ‖G x‖]
  exact mul_le_mul_of_nonneg_left
    (h.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) (by positivity)

lemma radial_bounds (r t : ℝ) : r ≤ 2 * radial r t ∧ t ≤ radial r t := by
  have hr : r ≤ radial r t := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hn : 0 ≤ radial r t := Real.sqrt_nonneg _
  exact ⟨by linarith, Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The second factor of `1+t²` absorbs the quadratic error in the mass ratio. -/
lemma radial_sq_decay (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ r ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      F (radial r t)^2 * ((1+r)^m * (1+t^2)^2) ≤ C := by
  let G := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) F F
  obtain ⟨C, hc, h⟩ := weighted_schwartz G m 2
  refine ⟨C, hc, fun r hr t ht => ?_⟩
  have he (x : ℝ) : ‖G x‖ = F x ^ 2 := by
    change ‖F x * F x‖ = _
    rw [← sq, Real.norm_of_nonneg (sq_nonneg _)]
  rw [← he]
  exact h r hr t ht _ (radial_bounds r t).1 (radial_bounds r t).2

/-- Both radii lie in the ray `[max (r/2) t, ∞)`, where the derivative
of the squared profile has the same uniform weighted bound. -/
lemma profile_sq_lipschitz (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ r ≥ (0:ℝ), ∀ t ≥ (0:ℝ), ∀ x y : ℝ,
      r ≤ 2*x → t ≤ x → r ≤ 2*y → t ≤ y →
      |F x ^ 2 - F y ^ 2| * ((1+r)^m * (1+t^2)) ≤ C * |x-y| := by
  let G := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) F F
  obtain ⟨C, hc, h⟩ := weighted_schwartz (SchwartzMap.derivCLM ℝ ℝ G) m 1
  refine ⟨C, hc, fun r hr t ht x y hx htx hy hty => ?_⟩
  let w := (1+r)^m * (1+t^2)
  have hw : 0 < w := by unfold w; positivity
  have hd (u : ℝ) (hu : u ∈ Ici (max (r/2) t)) : ‖deriv G u‖ ≤ C / w := by
    obtain ⟨hu₁, hu₂⟩ := max_le_iff.mp (mem_Ici.mp hu)
    rw [le_div_iff₀ hw]
    simpa only [SchwartzMap.derivCLM_apply, pow_one, w] using
      h r hr t ht u (by linarith) hu₂
  have hb := (convex_Ici (max (r/2) t)).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => G.differentiableAt) hd
    (show y ∈ Ici _ from max_le (by linarith) hty)
    (show x ∈ Ici _ from max_le (by linarith) htx)
  have hg (u : ℝ) : G u = F u ^ 2 := by rw [sq]; rfl
  rw [hg, hg, Real.norm_eq_abs, Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hw] at hb
  exact hb

lemma flat_weight_integral {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun t => flat s t / (1+t^2)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), flat s t / (1+t^2)) = 1 := by
  have h (t : ℝ) : flat s t / (1+t^2) = decayWeight s 1 t := by
    simp only [flat, decayWeight, one_pow, inv_one, div_eq_mul_inv, add_comm 1 (t^2)]
    ring
  simp_rw [h]
  simpa only [Real.one_rpow] using decayWeight_integral hs one_pos

/-- A pointwise estimate after removal of the flat density gives an
integral estimate with exactly the same constant. -/
lemma flat_weight_bound {s a C : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ha : 0 < a)
    {g : ℝ → ℝ} (hm : Measurable g)
    (h : ∀ t > (0:ℝ), |g t| * (a * (1+t^2)) ≤ C) :
    IntegrableOn (fun t => flat s t * g t) (Ioi 0) ∧
    |∫ t in Ioi (0:ℝ), flat s t * g t| * a ≤ C := by
  obtain ⟨hi, he⟩ := flat_weight_integral hs
  have hw : IntegrableOn (fun t => C/a * (flat s t / (1+t^2))) (Ioi 0) :=
    Integrable.const_mul hi _
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖flat s t * g t‖ ≤ C/a * (flat s t / (1+t^2)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have hp := flat_pos hs ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    have hg := (le_div_iff₀ (by positivity : 0 < a * (1+t^2))).mpr (h t ht)
    refine (mul_le_mul_of_nonneg_left hg hp.le).trans_eq ?_
    rw [div_eq_mul_inv C (a * _), mul_inv]
    ring
  have hf : Measurable (flat s) := by unfold flat; fun_prop
  refine ⟨Integrable.mono' hw (hf.mul hm).aestronglyMeasurable hb, ?_⟩
  have hle := norm_integral_le_of_norm_le hw hb
  rw [Real.norm_eq_abs, integral_const_mul, he, mul_one, le_div_iff₀ ha] at hle
  exact hle

private lemma profile_bound (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioo (0:ℝ) 1, ∀ r ≥ (0:ℝ),
      IntegrableOn (fun t => flat s t * F (radial r t)^2) (Ioi 0) ∧
      |profile F s r| * (1+r)^m ≤ C := by
  obtain ⟨C, hc, h⟩ := radial_sq_decay F m
  refine ⟨C, hc, fun s hs r hr => ?_⟩
  have hm : Measurable (fun t => F (radial r t)^2) := by
    unfold radial
    fun_prop
  refine flat_weight_bound hs (by positivity : 0 < (1+r)^m) hm fun t ht => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  refine le_trans ?_ (h r hr t ht.le)
  have : 1+t^2 ≤ (1+t^2)^2 := by nlinarith [sq_nonneg (t^2)]
  gcongr

lemma profile_integrand_integrable (F : 𝓢(ℝ,ℝ)) {s r : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ r) :
    IntegrableOn (fun t => flat s t * F (radial r t)^2) (Ioi 0) := by
  obtain ⟨_, _, h⟩ := profile_bound F 0
  exact (h s hs r hr).1

theorem profile_decay_Ioo (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioo (0:ℝ) 1, ∀ r ≥ (0:ℝ), profile F s r * (1+r)^m ≤ C := by
  obtain ⟨C, hc, h⟩ := profile_bound F m
  exact ⟨C, hc, fun s hs r hr =>
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (h s hs r hr).2⟩

theorem profile_decay (F : 𝓢(ℝ,ℝ)) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ r ≥ (0:ℝ), profile F s r * (1+r)^m ≤ C := by
  obtain ⟨C, hc, h⟩ := profile_decay_Ioo F m
  exact ⟨C, hc, fun s hs => h s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

end ConformalQFT.Lattice.Shell
