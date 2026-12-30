import ConformalPhi4.Abstract.Basic
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

open Dichotomy

namespace Bulk

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε ρ err : ℝ}
  {J : ℕ → ℕ → 𝓢(R3, ℝ) → ℝ} (u : Bulk V ε ρ err J)
  {f : 𝓢(R3, ℝ)} (hf : HasCompactSupport f)

include hf in
lemma summable (m N : ℕ) (v : ℝ × V) :
    Summable (fun z => u.mark N m f z v) := by
  obtain ⟨w,hw,h⟩ := u.majorant m f hf
  exact Summable.of_norm_bounded (hw.mul_right ‖v‖) (fun z => h N z v)

def test (hf : HasCompactSupport f) (m N : ℕ) : (ℝ × V) →ₗ[ℝ] ℝ where
  toFun v := ∑' z, u.mark N m f z v
  map_add' x y := by
    simp only [map_add]
    exact (u.summable hf m N x).tsum_add (u.summable hf m N y)
  map_smul' c x := by simp [tsum_mul_left]

lemma test_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N v, |u.test hf m N v| ≤ C * ‖v‖ := by
  obtain ⟨w,hw,h⟩ := u.majorant m f hf
  refine ⟨|∑' z, w z|,abs_nonneg _,fun N v => ?_⟩
  change |∑' z, u.mark N m f z v| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (u.summable hf m N v).norm).trans ?_
  refine ((u.summable hf m N v).norm.tsum_le_tsum (fun z => h N z v)
    (hw.mul_right ‖v‖)).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

lemma value (m N : ℕ) : u.test hf m N (it u.T N u.init) = J N m f :=
  (u.sum N m f hf).tsum_eq

/-- S measures the nonmass coordinates in physical units after normalizing the
mass scale. The forcing estimate comes from the unweighted Cauchy estimates. -/
theorem slope {S : (ℝ × V) → ℝ} {D τ : ℝ} (_hD : 0 ≤ D) (ht : 0 ≤ τ)
    (h0 : S (e V) = 0) (hstep : ∀ i x, ‖x.2‖ ≤ |x.1| → S (u.T i x) ≤ S x + D*|x.1|)
    (hg : τ+D ≤ τ*ρ) (n : ℕ) :
    S (it u.T n (e V)) ≤ τ * |(it u.T n (e V)).1| := by
  induction n with
  | zero => simp [it,h0]; positivity
  | succ n ih =>
    have hc : ‖(it u.T n (e V)).2‖ ≤ |(it u.T n (e V)).1| := by
      simpa only [zero_add] using (u.hyp.cone_iterate (w := e V) (k := 0)
        (by simp [it,e]) n).2
    have he := (u.hyp.cone n hc).1
    refine (hstep n _ hc).trans ?_
    rw [it,LinearMap.comp_apply]
    linarith only [ih,mul_le_mul_of_nonneg_left he ht,
      mul_le_mul_of_nonneg_right hg (abs_nonneg (it u.T n (e V)).1)]

theorem stable {S : (ℝ × V) → ℝ} {D τ c C B : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ τ)
    (h0 : S (e V) = 0) (hstep : ∀ i x, ‖x.2‖ ≤ |x.1| → S (u.T i x) ≤ S x + D*|x.1|)
    (hg : τ+D ≤ τ*ρ) (hc : 0 < c) (hC : 0 ≤ C)
    (probe : ∀ n x, (c+C*τ)*|x.1| ≤ |u.test hf 1 n x| + C*S x)
    (hJ : ∀ n, |J n 1 f| ≤ B) :
    ∀ n, ‖it u.T n u.init‖ ≤ (1-ε)^n * ‖u.init‖ := by
  obtain ⟨K,hK,hF⟩ := u.test_bound hf 1
  apply stable_of_bounded_pairing (B := B) u.hyp u.init hc hF hK
  · intro n
    have H := u.slope hD ht h0 hstep hg n
    linarith only [mul_le_mul_of_nonneg_left H hC,probe n (it u.T n (e V))]
  · intro n
    rw [u.value]
    exact hJ n

include hf in
theorem integrated (h : ∀ n, ‖it u.T n u.init‖ ≤ (1-ε)^n * ‖u.init‖) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, |J n m f| ≤ B * (1-ε)^n := by
  obtain ⟨K,hK,hF⟩ := u.test_bound hf m
  refine ⟨K * ‖u.init‖,by positivity,fun n => ?_⟩
  rw [← u.value hf]
  exact (hF n _).trans ((mul_le_mul_of_nonneg_left (h n) hK).trans_eq (by ring))
end Bulk
end ConformalPhi4.Abstract
