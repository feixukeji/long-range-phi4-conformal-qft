import ConformalQFT.RadialSpace
import ConformalQFT.Gap
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Closed spectral subspaces of radial quantization. A late start in
the time-lattice bound is harmless. In particular one can test generators
strictly inside a fixed small ball. -/

namespace ConformalQFT.Radial
open MeasureTheory Set Filter Topology ConformalPhi4
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Δ : ℝ} {S : Moments} {V : Tuple → H} {D : ℝ → H →L[ℂ] H}
    {R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H} {F : H ≃ₗᵢ[ℂ] H}
    {γ τ : ℝ}

namespace Realizes
omit [CompleteSpace H] in
private lemma map_real (T : H ≃ₗᵢ[ℂ] H) (a : ℝ) (v : H) :
    T (a • v) = a • T v := T.map_smul_of_tower a v

variable (h : Realizes Δ S V D R F)
include h

lemma adjoint (t : ℝ) (ht : 0 ≤ t) : IsSelfAdjoint (D t) := (h.2.2.2.2.2.1 t ht).1

lemma contract (t : ℝ) (ht : 0 ≤ t) : ‖D t‖ ≤ 1 := (h.2.2.2.2.2.1 t ht).2.1

lemma add_time (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (hs : 0 ≤ s) (v : H) :
    D (t+s) v = D t (D s v) := h.2.2.2.2.2.2.2 t ht s hs v

lemma on_tuple (t : ℝ) (ht : 0 ≤ t) (x : Tuple) :
    D t (V x) = Real.exp (-t * Δ * x.n) • V (shrink x _ (radius_mem ht)) :=
  (h.2.2.2.2.2.1 t ht).2.2 _ _

lemma on_empty (t : ℝ) (ht : 0 ≤ t) : D t (V empty) = V empty := by
  have he : shrink empty _ (radius_mem ht) = empty := by
    unfold shrink empty
    congr 1
    funext i
    exact Fin.elim0 i
  rw [h.on_tuple _ ht, he, show empty.n = 0 from rfl, Nat.cast_zero, mul_zero, Real.exp_zero, one_smul]

lemma rotate_time (A : R3 ≃ₗᵢ[ℝ] R3) (t : ℝ) (ht : 0 ≤ t) (v : H) :
    D t (R A v) = R A (D t v) := by
  have hh : (D t).comp (R A).toContinuousLinearEquiv.toContinuousLinearMap =
      (R A).toContinuousLinearEquiv.toContinuousLinearMap.comp (D t) := by
    refine ContinuousLinearMap.ext_on h.1 ?_
    rintro _ ⟨x,rfl⟩
    change D t (R A (V x)) = R A (D t (V x))
    have he : shrink (rotate A x) _ (radius_mem ht) =
        rotate A (shrink x _ (radius_mem ht)) := by
      unfold shrink rotate
      congr 1
      funext i
      simp
    rw [h.2.2.2.1, h.on_tuple _ ht, h.on_tuple _ ht, he, map_real, h.2.2.2.1]
    rfl
  exact DFunLike.congr_fun hh v

lemma flip_time (t : ℝ) (ht : 0 ≤ t) (v : H) : D t (F v) = F (D t v) := by
  have hh : (D t).comp F.toContinuousLinearEquiv.toContinuousLinearMap =
      F.toContinuousLinearEquiv.toContinuousLinearMap.comp (D t) := by
    refine ContinuousLinearMap.ext_on h.1 ?_
    rintro _ ⟨x,rfl⟩
    change D t (F (V x)) = F (D t (V x))
    rw [h.2.2.1, map_smul, h.on_tuple _ ht, map_real, h.2.2.1, smul_comm]
    rfl
  exact DFunLike.congr_fun hh v

lemma inner_double (t : ℝ) (ht : 0 ≤ t) (v : H) :
    ‖⟪v,D (t+t) v⟫_ℂ‖ = ‖D t v‖^2 := by
  rw [h.add_time _ ht _ ht, ← ContinuousLinearMap.adjoint_inner_left,
    (h.adjoint _ ht).adjoint_eq, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

lemma sharpen {v : H} (hg : 0 < γ) (ht : 0 < τ)
    (hd : ∀ β ∈ Ioo (0:ℝ) γ, ∃ C > (0:ℝ), ∀ k : ℕ,
      ‖⟪v,D (k*τ) v⟫_ℂ‖ ≤ C * Real.exp (-(k*τ)*β)) :
    ∀ t ≥ 0, ‖D t v‖ ≤ Real.exp (-t*γ) * ‖v‖ := by
  refine gap_of_dense D h.adjoint h.contract h.add_time {v} ht hg ?_ v
    (subset_closure (mem_singleton v))
  rintro _ rfl
  exact hd

lemma sharpen_norm {v : H} (hg : 0 < γ) {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ t ≥ 0, ‖D t v‖ ≤ C * Real.exp (-t*γ)) :
    ∀ t ≥ 0, ‖D t v‖ ≤ Real.exp (-t*γ) * ‖v‖ := by
  refine h.sharpen hg one_pos fun β hβ => ⟨‖v‖ * C + 1, by positivity, fun k => ?_⟩
  have ht : 0 ≤ (k:ℝ)*1 := by positivity
  refine (norm_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_left (hd _ ht)
    (norm_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hβ.2.le (neg_nonpos.mpr ht)))
    (Real.exp_pos _).le (by positivity)

def fast (hg : 0 < γ) : Submodule ℂ H where
  carrier := {v | ∀ t ≥ 0, ‖D t v‖ ≤ Real.exp (-t*γ) * ‖v‖}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    refine h.sharpen_norm hg (add_nonneg (norm_nonneg v) (norm_nonneg w)) fun t ht => ?_
    rw [map_add, mul_comm, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hv t ht) (hw t ht))
  smul_mem' := by
    intro c v hv t ht
    rw [map_smul, norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv t ht) (norm_nonneg _)

lemma fast_closed (hg : 0 < γ) : IsClosed (h.fast hg : Set H) := by
  change IsClosed {v | ∀ t ≥ 0, ‖D t v‖ ≤ Real.exp (-t*γ) * ‖v‖}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (D _).continuous.norm (continuous_const.mul continuous_norm)

lemma fast_of_time (hg : 0 < γ) {s : ℝ} (hs : 0 ≤ s) {v : H} (hv : D s v ∈ h.fast hg) :
    v ∈ h.fast hg := by
  refine h.sharpen_norm hg (mul_nonneg (norm_nonneg v) (Real.exp_pos (s*γ)).le) ?_
  intro t ht
  have hb (r : ℝ) (hr : 0 ≤ r) : ‖D r v‖ ≤ ‖v‖ :=
    ((D r).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (h.contract _ hr))
  rw [mul_assoc, ← Real.exp_add, ← add_mul, ← sub_eq_add_neg]
  rcases le_total t s with hts | hst
  · exact (hb t ht).trans (le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hts) hg.le)))
  have h₀ := sub_nonneg.mpr hst
  have he := hv (t-s) h₀
  rw [← h.add_time _ h₀ _ hs, sub_add_cancel, neg_sub, mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (hb s hs) (Real.exp_pos _).le)

lemma fast_rotate (hg : 0 < γ) {v : H} (hv : v ∈ h.fast hg) (A : R3 ≃ₗᵢ[ℝ] R3) :
    R A v ∈ h.fast hg := by
  intro t ht
  rw [h.rotate_time A t ht, (R A).norm_map, (R A).norm_map]
  exact hv t ht

lemma fast_flip (hg : 0 < γ) {v : H} (hv : v ∈ h.fast hg) : F v ∈ h.fast hg := by
  intro t ht
  rw [h.flip_time t ht, F.norm_map, F.norm_map]
  exact hv t ht

end Realizes
end
end ConformalQFT.Radial
