import ConformalQFT.RadialKernel
import ConformalQFT.Hilbert
import ConformalQFT.Gap

/-! The positive Gram kernel determines a contraction on the completion.
The bound on each finite combination can have a different constant: doubling
the elapsed time repeatedly eliminates it. -/
open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Radial
open ConformalPhi4 Flow.FC
open private sharpen_doubling from ConformalQFT.Gap
noncomputable section
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Tuple → H} {S : Moments} {Δ : ℝ} {ν : Law}

lemma radius_mem {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ∈ Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

def shifted (Δ : ℝ) (V : Tuple → H) (t : ℝ) (x : Tuple) :=
  if h : 0 ≤ t then Real.exp (-t*Δ*x.n) • V (shrink x _ (radius_mem h)) else V x

lemma shifted_eq {t : ℝ} (ht : 0 ≤ t) (x : Tuple) :
    shifted Δ V t x = Real.exp (-t*Δ*x.n) • V (shrink x _ (radius_mem ht)) :=
  dif_pos ht

@[simp] lemma shifted_zero (Δ : ℝ) (V : Tuple → H) (x : Tuple) : shifted Δ V 0 x = V x := by
  rw [shifted_eq le_rfl]
  have eq : shrink x _ (radius_mem le_rfl) = x := by
    cases x
    unfold shrink
    congr 1
    funext i
    simp
  rw [eq]; simp

variable (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (hV : ∀ x y, ⟪V x,V y⟫_ℂ = (kernel Δ S x y : ℂ))

include hV in
lemma inner_shifted (x y : Tuple) (t : ℝ) (ht : 0 ≤ t) :
    ⟪V x, shifted Δ V t y⟫_ℂ = (scaled S Δ x y (Real.exp (-t)) : ℂ) := by
  rw [shifted_eq ht,inner_smul_right_eq_smul,hV,scaled_eq S Δ x y (radius_mem ht),
    Complex.real_smul,Complex.ofReal_mul,← Real.exp_mul,mul_assoc]

include hi hs hV in
lemma shifted_inner (x y : Tuple) (t : ℝ) (ht : 0 ≤ t) :
    ⟪shifted Δ V t x,V y⟫_ℂ = ⟪V x,shifted Δ V t y⟫_ℂ := by
  rw [inner_shifted hV _ _ _ ht,shifted_eq ht,inner_smul_left_eq_smul,hV,
    ← scaled_symmetric hi hs x y (radius_mem ht),
    Complex.real_smul,Complex.ofReal_mul,← Real.exp_mul,mul_assoc]

lemma shrink_shrink (x : Tuple) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    shrink (shrink x _ (radius_mem hu)) _ (radius_mem ht) =
      shrink x _ (radius_mem (add_nonneg ht hu)) := by
  cases x
  unfold shrink
  congr 1
  funext i
  rw [smul_smul,neg_add,Real.exp_add]

lemma shifted_twice (Δ : ℝ) (V : Tuple → H) (x : Tuple) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Real.exp (-u*Δ*x.n) • shifted Δ V t (shrink x _ (radius_mem hu)) =
      shifted Δ V (t+u) x := by
  rw [shifted_eq ht,shifted_eq (add_nonneg ht hu),shrink_shrink x ht hu,smul_smul,← Real.exp_add,
    show (shrink x _ (radius_mem hu)).n = x.n from rfl]
  congr 2
  ring

include hi hs hV in
lemma double_inner (x y : Tuple) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ⟪shifted Δ V t x,shifted Δ V u y⟫_ℂ =
      (scaled S Δ x y (Real.exp (-(t+u))) : ℂ) := by
  rw [shifted_eq hu,inner_smul_right_eq_smul,shifted_inner hi hs hV _ _ _ ht,
    ← inner_smul_right_eq_smul,shifted_twice _ _ _ ht hu,inner_shifted hV _ _ _ (add_nonneg ht hu)]

def packet {n : ℕ} (V : Tuple → H) (Δ : ℝ) (x : Fin n → Tuple) (a : Fin n → ℂ) (t : ℝ) :=
  ∑ i, a i • shifted Δ V t (x i)

include hi hs hV in
lemma packet_square {n : ℕ} (x : Fin n → Tuple) (a : Fin n → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖packet V Δ x a t‖^2 = ‖⟪packet V Δ x a 0,packet V Δ x a (t+t)⟫_ℂ‖ := by
  have he : ⟪packet V Δ x a t,packet V Δ x a t⟫_ℂ =
      ⟪packet V Δ x a 0,packet V Δ x a (t+t)⟫_ℂ := by
    simp only [packet,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
      double_inner hi hs hV _ _ ht ht,double_inner hi hs hV _ _ le_rfl (add_nonneg ht ht),zero_add]
  rw [← he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm]

include hi hs hV in
theorem contraction_bound (hd : 0 < Δ) (hb : NearestNeighborBound Δ S)
    (h₀ : ∀ x, S 0 x = 1) (h₁ : ∀ x, S 1 x = 0)
    (n : ℕ) (x : Fin n → Tuple) (a : Fin n → ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ‖∑ i, a i • shifted Δ V t (x i)‖ ≤ ‖∑ i, a i • V (x i)‖ := by
  choose B _ hB using fun i j => scaled_bounded hd hb h₀ h₁ (x i) (x j)
  let v := packet V Δ x a
  have hm : ∀ u ≥ 0, ‖v u‖^2 ≤ ∑ j, ∑ i, ‖a j‖ * (‖a i‖ * B i j) := by
    intro u hu
    have h := add_nonneg hu hu
    rw [show ‖v u‖^2 = _ from packet_square hi hs hV x a hu]
    simp only [packet,inner_sum,inner_smul_right]
    refine (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_)
    simp only [sum_inner,inner_smul_left,shifted_zero,inner_shifted hV _ _ _ h,mul_sum]
    refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hB i j _ (radius_mem h)) (norm_nonneg _)) (norm_nonneg _)
  have hu := sharpen_doubling (fun u => ‖v u‖) (norm_nonneg (v 0)) hm
    (fun u hu => (packet_square hi hs hV x a hu).trans_le (norm_inner_le_norm _ _)) t ht
  simpa only [v,packet,shifted_zero] using hu

include hi hs hV in
theorem dilations [CompleteSpace H] (hd : 0 < Δ) (hb : NearestNeighborBound Δ S)
    (h₀ : ∀ x, S 0 x = 1) (h₁ : ∀ x, S 1 x = 0)
    (hdense : Dense (Submodule.span ℂ (range V) : Set H)) :
    ∃ D : ℝ → H →L[ℂ] H, ∀ t ≥ 0, ‖D t‖ ≤ 1 ∧ ∀ x, D t (V x) = shifted Δ V t x := by
  have h (t : ℝ) : ∃ A : H →L[ℂ] H, 0 ≤ t → ‖A‖ ≤ 1 ∧ ∀ x, A (V x) = shifted Δ V t x := by
    by_cases ht : 0 ≤ t
    · obtain ⟨A,hA⟩ := extend_contraction V (shifted Δ V t) hdense fun n x a =>
        contraction_bound hi hs hV hd hb h₀ h₁ n x a t ht
      exact ⟨A,fun _ => hA⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose D hD using h
  exact ⟨D,hD⟩

end
end ConformalQFT.Radial
