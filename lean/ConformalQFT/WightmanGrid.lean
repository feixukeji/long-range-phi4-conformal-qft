import ConformalQFT.WightmanCompress
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Convex

/-! Finite exponential interpolants for a symmetric curve. We interpolate
at even powers of the compressed shift so that the eigenvalue signs
have no effect. The two extreme grid norms control the whole strip. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1500000

def band (r : ℝ) := {z : ℂ | -r < z.re ∧ z.re < r}

lemma band_open (r : ℝ) : IsOpen (band r) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma band_connected (r : ℝ) : IsPreconnected (band r) :=
  ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected

lemma band_zero {r : ℝ} (hr : 0 < r) : 0 ∈ band r := ⟨neg_lt_zero.mpr hr,hr⟩

private def wave (n : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  if a = 0 then 0 else Complex.exp ((z+1)*n*(Real.log (a^2) : ℂ))

private lemma wave_diff (n : ℕ) (a : ℝ) : Differentiable ℂ (wave n a) := by
  unfold wave
  by_cases h : a = 0 <;> simp only [h,if_true,if_false] <;> fun_prop

private lemma wave_point {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (a : ℝ) :
    wave n a (((k:ℝ)/n-1:ℝ) : ℂ) = (a:ℂ)^(2*k) := by
  by_cases ha : a = 0
  · simp [ha,wave,show 2*k ≠ 0 by positivity]
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [wave,if_neg ha,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast,Complex.ofReal_natCast,sub_add_cancel,div_mul_cancel₀ _ hn',
    Complex.exp_nat_mul,← Complex.ofReal_exp,Real.exp_log (sq_pos_of_ne_zero ha),
    Complex.ofReal_pow,pow_mul]

private lemma wave_norm {z : ℂ} (hz : z ∈ band 1) (n : ℕ) (a : ℝ) :
    ‖wave n a z‖ ≤ max 1 ‖(a:ℂ)^(4*n)‖ := by
  unfold wave
  split
  · rw [norm_zero]; exact le_max_of_le_left zero_le_one
  next ha =>
    rw [Complex.norm_exp]
    simp only [Complex.mul_re,Complex.add_re,Complex.one_re,Complex.natCast_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_im,mul_zero,sub_zero]
    have h₁ : 0 ≤ z.re+1 := by linarith [hz.1]
    rcases le_total (Real.log (a^2)) 0 with h|h
    · exact le_max_of_le_left (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
    refine le_max_of_le_right ?_
    calc
      _ ≤ Real.exp ((2*n:ℝ)*Real.log (a^2)) := by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [hz.2]) (by positivity)) h
      _ = ‖(a:ℂ)^(4*n)‖ := by
        rw [show (2*n:ℝ) = ((2*n:ℕ):ℝ) by push_cast; rfl,Real.exp_nat_mul,
          Real.exp_log (sq_pos_of_ne_zero ha),show 4*n = 2*(2*n) by omega,
          pow_mul (a:ℂ),norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma interpolant (u : ℕ → H) {n : ℕ} (hn : 0 < n)
    (hs : ∀ i ≤ 4*n, ∀ j ≤ 4*n, ⟪u (i+1),u j⟫_ℂ = ⟪u i,u (j+1)⟫_ℂ) :
    ∃ F : ℂ → H, Differentiable ℂ F ∧ (∀ z ∈ band 1, ‖F z‖^2 ≤ ‖u 0‖^2 + ‖u (4*n)‖^2) ∧
      ∀ k : ℕ, 0 < k → k ≤ 2*n → F ((k:ℝ)/n-1 : ℝ) = u (2*k) := by
  obtain ⟨d,B,a,c,he⟩ := diagonalize u (4*n) hs
  let f (z : ℂ) := WithLp.toLp 2 (fun i => wave n (a i) z * c i)
  have hd : Differentiable ℂ f :=
    (differentiable_piLp 2).mpr fun i => (wave_diff n (a i)).mul_const _
  refine ⟨B ∘ f,B.toContinuousLinearMap.differentiable.comp hd,fun z hz => ?_,fun k hk hkn => ?_⟩
  · rw [← he 0 (Nat.zero_le _),← he (4*n) le_rfl,Function.comp_apply,B.norm_map,B.norm_map,
      B.norm_map,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [f,pow_zero,one_mul,norm_mul,mul_pow]
    rcases le_max_iff.mp (wave_norm hz n (a i)) with h|h
    · exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (sq_nonneg _)
        (by simpa using pow_le_pow_left₀ (norm_nonneg _) h 2)) (by positivity)
    · exact le_add_of_nonneg_of_le (sq_nonneg _) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _))
  · simp only [Function.comp_apply,f,wave_point hn hk]
    exact he _ (by omega)

def SymmetricCurve (u : ℝ → H) (r : ℝ) : Prop :=
  ContinuousOn u (Icc (-2*r) (2*r)) ∧
  ∀ x ∈ Icc (-2*r) (2*r), ∀ y ∈ Icc (-2*r) (2*r),
    ∀ x' ∈ Icc (-2*r) (2*r), ∀ y' ∈ Icc (-2*r) (2*r),
      x+y = x'+y' → ⟪u x,u y⟫_ℂ = ⟪u x',u y'⟫_ℂ

lemma grid {u : ℝ → H} (h : SymmetricCurve u 1) {n : ℕ} (hn : 0 < n) :
    ∃ F : ℂ → H, Differentiable ℂ F ∧
      (∀ z ∈ band 1, ‖F z‖ ≤ Real.sqrt (‖u (-1)‖^2 + ‖u 1‖^2)) ∧
      ∀ k : ℕ, 0 < k → k ≤ 2*n → F ((k:ℝ)/n-1 : ℝ) = u ((k:ℝ)/n-1) := by
  let t (k : ℕ) := (k:ℝ)/(2*n)-1
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi (i : ℕ) (h : i ≤ 4*n+1) : t i ∈ Icc (-2*1:ℝ) (2*1) := by
    have hp : (i:ℝ) ≤ 4*n+1 := by exact_mod_cast h
    have hq : (i:ℝ)/(2*n) ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hl : 0 ≤ (i:ℝ)/(2*n) := by positivity
    unfold t
    constructor <;> linarith
  have hs (i : ℕ) (h₁ : i ≤ 4*n) (j : ℕ) (h₂ : j ≤ 4*n) :
      ⟪u (t (i+1)),u (t j)⟫_ℂ = ⟪u (t i),u (t (j+1))⟫_ℂ := by
    apply h.2 _ (hi _ (by omega)) _ (hi _ (by omega)) _ (hi _ (by omega)) _ (hi _ (by omega))
    simp only [t,Nat.cast_add,Nat.cast_one]
    ring
  obtain ⟨F,hd,hb,he⟩ := interpolant (u ∘ t) hn hs
  refine ⟨F,hd,fun z hz => ?_,fun k hk hk' => ?_⟩
  · have ht : t (4*n) = 1 := by unfold t; push_cast; field_simp; ring
    apply Real.le_sqrt_of_sq_le
    simpa [Function.comp_def,ht,show t 0 = -1 by simp [t]] using hb z hz
  · rw [he k hk hk',Function.comp_apply]
    congr 1
    unfold t
    push_cast
    field_simp

end
end ConformalQFT.Spacetime.Wick
