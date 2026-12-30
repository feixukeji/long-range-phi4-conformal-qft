import ConformalQFT.SpinUniquenessSite
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! Passing from dual tests to an actual finite mixture of even color
constraints, by separation in the space of tensors. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1400000
variable {R ι : Type} [Ring R] [Fintype R] [Fintype ι]

open scoped Classical in
def mask (H : Subring R) : R → ℝ := fun r => if r ∈ H then 1 else 0

omit [Fintype R] in
@[simp] lemma mask_zero (H : Subring R) : mask H 0 = 1 := by simp [mask]

lemma dot_mask (H : Subring R) (f : R → ℝ) :
    (∑ r, f r * mask H r) = ∑ r ∈ colors H, f r := by
  classical
  simp [colors,mask,Finset.sum_filter]

omit [Ring R] in
private lemma coordinate [DecidableEq R] (L : StrongDual ℝ (R → ℝ)) (x : R → ℝ) :
    ∑ r, L (Pi.single r (1:ℝ)) * x r = L x := by
  classical
  have he : x = ∑ r, x r • Pi.single r (1:ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_rhs => rw [he,_root_.map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]

lemma decompose (p : Subring R → Prop) (x : R → ℝ)
    (h : ∀ f : R → ℝ, (∀ H, p H → 0 ≤ ∑ r ∈ colors H, f r) → 0 ≤ ∑ r, f r * x r) :
    ∃ (J : Type) (_ : Fintype J) (H : J → Subring R) (w : J → ℝ),
      (∀ j, p (H j)) ∧ (∀ j, 0 ≤ w j) ∧ ∀ r, x r = ∑ j, w j * mask (H j) r := by
  classical
  have h0 (r : R) : 0 ≤ x r := by
    simpa [Pi.single_apply,ite_mul] using h (Pi.single r 1)
      (fun _ _ => Finset.sum_nonneg fun i _ => by by_cases hi : i = r <;> simp [hi])
  by_cases hx : x 0 = 0
  · refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun j => j.elim,fun j => j.elim,?_⟩
    intro r
    have he := h (fun i => (Pi.single 0 (1:ℝ) : R → ℝ) i - (Pi.single r (1:ℝ) : R → ℝ) i)
      (fun H _ => by
        rw [Finset.sum_sub_distrib]
        by_cases hr : r ∈ H <;> simp [Pi.single_apply,hr])
    simp [Pi.single_apply,sub_mul,Finset.sum_sub_distrib,ite_mul,hx] at he
    simpa using le_antisymm he (h0 r)
  have hpos := lt_of_le_of_ne (h0 0) (Ne.symm hx)
  let K := {y : R → ℝ | ∃ H, p H ∧ mask H = y}
  have hK : K.Finite := by
    have hf : Finite (Subring R) := Finite.of_injective (fun H : Subring R => (H : Set R))
      SetLike.coe_injective
    exact (Set.finite_range mask).subset fun _ ⟨H,_,he⟩ => ⟨H,he⟩
  have hm : (x 0)⁻¹ • x ∈ convexHull ℝ K := by
    by_contra hn
    obtain ⟨L,u,hl,hr⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ K)
      (hK.isCompact_convexHull ℝ).isClosed hn
    let f (r : R) := L (Pi.single r (1:ℝ)) - (Pi.single 0 u : R → ℝ) r
    have he (y : R → ℝ) : (∑ r, f r * y r) = L y - u * y 0 := by
      unfold f
      simp only [sub_mul,Finset.sum_sub_distrib,coordinate]
      simp [Pi.single_apply,ite_mul]
    have ht := h f (fun H hH => by
      rw [← dot_mask,he,mask_zero,mul_one]
      exact sub_nonneg.mpr (hr _ (subset_convexHull ℝ K ⟨H,hH,rfl⟩)).le)
    rw [he] at ht
    rw [map_smul,smul_eq_mul,inv_mul_lt_iff₀ hpos] at hl
    linarith
  obtain ⟨J,hJ,w,y,hw,_,hy,he⟩ := mem_convexHull_iff_exists_fintype.mp hm
  choose H hH hmask using hy
  refine ⟨J,hJ,H,fun j => x 0 * w j,hH,fun j => mul_nonneg hpos.le (hw _),fun r => ?_⟩
  have he' := congrFun he r
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he'
  simp_rw [hmask, mul_assoc,← Finset.mul_sum,he',mul_inv_cancel_left₀ hx]

theorem vertex_mixture (a : ℝ) {g : ℝ} (hg : 0 < g) (c : ι → R →+* Bit) :
    ∃ (J : Type) (_ : Fintype J) (H : J → Subring R) (w : J → ℝ),
      (∀ j, ∀ r ∈ H j, ∑ i, c i r = 0) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ r, vertex a g (fun i => c i r) = ∑ j, w j * mask (H j) r :=
  decompose (fun H => ∀ r ∈ H, ∑ i, c i r = 0) _ fun f hf =>
    vertex_nonneg a hg c f (fun H _ h => hf H h)

end
end ConformalQFT.Lattice.Uniqueness.Tangle
