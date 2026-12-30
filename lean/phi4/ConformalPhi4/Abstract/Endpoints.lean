import ConformalPhi4.Abstract.Spatial
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000


def SmallEnd (U : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ n, ∀ i ≥ n, ∀ j, |U i j| ≤ ε

variable {K L Δ s r : ℝ}

lemma small_of_majorant {U : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (h : ∀ i j, |U i j| ≤ b i) (hb : Tendsto b atTop (𝓝 0)) : SmallEnd U := by
  intro ε hε
  obtain ⟨i,hi⟩ := eventually_atTop.mp (hb.eventually_le_const hε)
  exact ⟨i,fun n hn m => (h n m).trans (hi n hn)⟩

namespace Infrared
open Budget
variable {I : ℕ → ℕ → ℝ}
theorem bound (u : Infrared K s r L I) (p : Budget K s r) (hl : 0 < L) (m N : ℕ) :
    |I N m| ≤ K * (1 + size K s r*K + size K s r*K) * (L*(r*r))^m := by
  obtain ⟨c,b,e,h,h₀,H⟩ := u.cost N
  obtain ⟨_,hb,he,_⟩ := p.source_bounds h h₀ m
  have hs := p.pos
  have hr := p.rp
  have hk := p.kn
  have hn := h.nonneg m
  have hsr := pow_le_pow_left₀ hs.le p.gap.le m
  refine (H m).trans ?_
  calc
    _ ≤ K * L^m * ((r^m)^2 + r^m * (size K s r*K*r^m) + size K s r*K*(r^m)^2) := by gcongr
    _ = _ := by rw [mul_pow,mul_pow]; ring

theorem small (u : Infrared K s r L I) (p : Budget K s r) (hl : 0 < L)
    (gap : L*(r*r) < 1) : SmallEnd (Function.swap I) := by
  apply small_of_majorant (u.bound p hl)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by have := p.rp; positivity : 0 ≤ L*(r*r)) gap).const_mul
      (K * (1 + size K s r*K + size K s r*K))
end Infrared

namespace Cut
variable {σ kernel : R3 → ℝ} {f : 𝓢(R3, ℝ)} {W : ℕ → ℕ → ℝ}
  {T V : ℕ → ℕ → R3 → ℝ} (u : Cut L Δ σ f kernel W T V)

/-- Only a local bound on σ is needed, on the one-neighbourhood of supp f. -/
lemma upper_bound (hl : 1 < L) (hi : Integrable kernel)
    (hk : ∀ x, 1 < ‖x‖ → kernel x = 0)
    {A B D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hs : ∀ x y, f x ≠ 0 → ‖x-y‖ ≤ 1 → |(σ x + σ y)/2| ≤ A)
    (hf : ∀ x, |f x| ≤ B) (N m : ℕ) (hv : ∀ y, |V N m y| ≤ D) :
    |u.uv N m| ≤ (∫ x, |f x|) * A * (∫ y, |kernel y|) *
      (((L^N)^(2*Δ) * B + (L^N)^(Δ+3)*D) * ((L^N)^3)⁻¹) := by
  let t := L^N
  let M := t^(2*Δ) * B + t^(Δ+3)*D
  let J := ∫ y, |kernel y|
  have ht : 0 < t := pow_pos (zero_lt_one.trans hl) _
  have ht1 : 1 ≤ t := one_le_pow₀ hl.le
  have hm : 0 ≤ M := by unfold M; positivity
  have hI : Integrable (fun x => |f x| * (A*M*((t^3)⁻¹*J))) :=
    f.integrable.abs.mul_const _
  rw [u.upper,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hI (Eventually.of_forall fun x => ?_)).trans_eq ?_
  · have hy : Integrable (fun y => |f x| * A * M * |kernel (t • (x-y))|) :=
      ((hi.abs.comp_smul ht.ne').comp_sub_left x).const_mul _
    refine (norm_integral_le_of_norm_le hy (Eventually.of_forall fun y => ?_)).trans_eq ?_
    · change ‖(σ x + σ y)/2 * kernel (t • (x-y)) * f x *
        ((1/2:ℝ) * t^(2*Δ) * f y - t^(Δ+3) * V N m y)‖ ≤ _
      by_cases hx : f x = 0
      · simp [hx]
      by_cases hxy : ‖x-y‖ ≤ 1
      · have hsub : |(1/2:ℝ) * t^(2*Δ) * f y - t^(Δ+3) * V N m y| ≤ M := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),
            abs_of_pos (by positivity : 0 < t^(2*Δ)),abs_of_pos (by positivity : 0 < t^(Δ+3))]
          unfold M
          exact add_le_add (mul_le_mul (mul_le_of_le_one_left (by positivity) (by norm_num))
            (hf y) (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left (hv y) (by positivity))
        rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hs x y hx hxy) (abs_nonneg _)) (abs_nonneg _)) hsub (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      · have hxy' : 1 < ‖t • (x-y)‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
          exact (not_le.mp hxy).trans_le (le_mul_of_one_le_left (norm_nonneg _) ht1)
        simp [hk _ hxy']
    · rw [integral_const_mul,integral_sub_left_eq_self (fun y => |kernel (t • y)|) volume x,
        Measure.integral_comp_smul volume (fun y => |kernel y|) t,
        show Module.finrank ℝ R3 = 3 by simp,abs_of_pos (by positivity : 0 < (t^3)⁻¹),smul_eq_mul]
      unfold J
      ring
  · rw [integral_mul_const]; unfold M J t; ring

theorem small (hl : 1 < L) (hd : 2*Δ < 3) (hi : Integrable kernel)
    (hk : ∀ x, 1 < ‖x‖ → kernel x = 0)
    {A B D d : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hD : 0 ≤ D)
    (hs : ∀ x y, f x ≠ 0 → ‖x-y‖ ≤ 1 → |(σ x + σ y)/2| ≤ A)
    (hf : ∀ x, |f x| ≤ B) (hn : 0 ≤ d) (gap : L^Δ * d < 1)
    (hv : ∀ N m y, |V N m y| ≤ D * d^N) : SmallEnd u.uv := by
  have hL := zero_lt_one.trans hl
  let C := (∫ x, |f x|) * A * (∫ y, |kernel y|)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ L^(2*Δ-3))
    (Real.rpow_lt_one_of_one_lt_of_neg hl (by linarith))
  have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ L^Δ*d) gap
  have H := ((ht.mul_const B).add (ht'.mul_const D)).const_mul C
  simp only [zero_mul,add_zero,mul_zero] at H
  refine small_of_majorant (fun N m => (u.upper_bound hl hi hk ha hb (by positivity :
    0 ≤ D*d^N) hs hf N m (hv N m)).trans_eq ?_) H
  have h1 : (L^N)^(2*Δ) = (L^(2*Δ-3))^N * (L^N)^3 := by
    rw [← Real.rpow_mul_natCast hL.le, mul_comm (2*Δ-3), Real.rpow_natCast_mul hL.le,
      ← Real.rpow_natCast (L^N) 3,← Real.rpow_add (by positivity)]
    norm_num
  have h2 : (L^N)^(Δ+3) = (L^Δ)^N * (L^N)^3 := by
    rw [Real.rpow_add (by positivity),← Real.rpow_natCast_mul hL.le,mul_comm (N:ℝ),
      Real.rpow_mul_natCast hL.le,Real.rpow_ofNat]
  rw [h1,h2,mul_pow (L^Δ)]
  unfold C
  field_simp
end Cut
end ConformalPhi4.Abstract
