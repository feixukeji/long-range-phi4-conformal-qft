import ConformalQFT.SpinPhases

/-! A direct bound in the massive phase. The coordinate integration by
parts has a nonnegative fourth-order correction. The kinetic diagonal
cancels the row sum, leaving the ordinary quadratic coefficient. -/
open MeasureTheory Set Filter Topology
namespace ConformalQFT.Lattice
namespace Griffiths
open private drift direction coord_deriv log_deriv from ConformalQFT.SpinBoundParts
open private row_bound from ConformalQFT.SpinBoundFourth
noncomputable section
set_option maxHeartbeats 1500000
variable {s g m : ℝ} {E : Finset Site}

lemma mixed_nn (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (i j : E) :
    0 ≤ mixed s g m 0 i j := by
  simpa [mixed,obs,Fin.prod_univ_two,replace,i.property,j.property] using
    moment_nonneg hs hg m le_rfl E ![i.val,j.val]

lemma mixed_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (i j : E) :
    2 * A s g m * mixed s g m 0 i j ≤
      (if i = j then partition s g m 0 E else 0) +
      ∑ k : E, coupling s (i.val-k.val) * mixed s g m 0 k j := by
  let P (k : E) (t : Space E) := coupling s (i.val-k.val) * (W s g m 0 t * (t k * t j))
  let Q (t : Space E) := W s g m 0 t * (t i ^ 3 * t j)
  let D (t : Space E) := W s g m 0 t * drift s g m 0 i t
  let X (t : Space E) := ∑ k, P k t
  let Y (t : Space E) := 2 * A s g m * (W s g m 0 t * (t i * t j))
  have hP (k : E) : Integrable (P k) := (mixed_int hs hg m 0 k j).const_mul _
  have hX : Integrable X := integrable_finsetSum _ fun k _ => hP k
  have hY : Integrable Y := (mixed_int hs hg m 0 i j).const_mul _
  have he : Q = fun t : Space E => W s g m 0 t * obs E ![i.val,i.val,i.val,j.val] t := by
    funext t
    unfold Q
    apply congrArg (W s g m 0 t * ·)
    simp [obs,Fin.prod_univ_succ,replace,i.property,j.property]
    ring
  have hQ : Integrable Q := by rw [he]; exact moment_integrable hs hg m 0 E _
  have hQ' : 0 ≤ ∫ t, Q t := by rw [he]; exact moment_nonneg hs hg m le_rfl E _
  have hd (t : Space E) : HasLineDerivAt ℝ (W s g m 0) (D t) t (direction i) := by
    have hl := log_deriv s g m 0 t i
    unfold HasLineDerivAt at hl ⊢
    simpa only [D,W,zero_smul,add_zero] using hl.exp
  have hf : (fun t : Space E => D t * t j) = fun t => X t - Y t - 4 * g * Q t := by
    funext t
    have hp : X t = W s g m 0 t * (∑ k : E, coupling s (i.val-k.val) * t k) * t j := by
      unfold X P
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hp]
    unfold D drift Q Y
    ring
  have hi : Integrable (fun t : Space E => D t * t j) := by
    rw [hf]; exact (hX.sub hY).sub (hQ.const_mul _)
  have hj : Integrable (fun t : Space E => W s g m 0 t * t j) := by
    simpa only [pow_one] using raw_int hs hg m 0 1 j
  let a : ℝ := if j = i then 1 else 0
  have hv := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) (v := direction i)
    (f := W s g m 0) (f' := D) (g := fun t => t j) (g' := fun _ => a)
    hi ((weight_integrable hs hg m 0 E).mul_const a) hj (fun t _ => hd t)
    (fun t _ => coord_deriv t i j)
  change (∫ t : Space E, W s g m 0 t * a) = -∫ t, D t * t j at hv
  have ha : (∫ t : Space E, W s g m 0 t * a) = if i = j then partition s g m 0 E else 0 := by
    rw [integral_mul_const]
    by_cases h : i = j <;> simp [partition,a,h,eq_comm]
  have hXY : Integrable (fun t => X t - Y t) := hX.sub hY
  rw [ha,hf,integral_sub hXY (hQ.const_mul _),integral_sub hX hY,
    integral_const_mul (4*g) Q] at hv
  have hx : (∫ t, X t) = ∑ k : E, coupling s (i.val-k.val) * mixed s g m 0 k j := by
    unfold X
    rw [integral_finsetSum _ fun k _ => hP k]
    simp only [P,integral_const_mul,mixed]
  have hy : (∫ t, Y t) = 2 * A s g m * mixed s g m 0 i j := integral_const_mul _ _
  linarith only [hv,hx,hy,mul_nonneg hg.le hQ']

lemma column_sum (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (j : E) :
    (2 * m - 12 * g * variance s) * ∑ i : E, mixed s g m 0 i j ≤ partition s g m 0 E := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => mixed_bound hs hg m i j
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),
    Finset.sum_comm] at h
  have h₁ : (∑ k : E, ∑ i : E, coupling s (i.val-k.val) * mixed s g m 0 k j) ≤
      kinetic s 0 * ∑ k : E, mixed s g m 0 k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_mul]
    have hsym (i : E) : coupling s (i.val-k.val) = coupling s (k.val-i.val) := by
      rw [← coupling_even,neg_sub]
    simp_rw [hsym]
    exact mul_le_mul_of_nonneg_right (row_bound hs k) (mixed_nn hs hg m k j)
  unfold A at h
  linarith only [h,h₁]

lemma finite_row (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (hm : 6*g*variance s < m) (hE : (0:Site) ∈ E) :
    ∑ x ∈ E, pair (finiteLaw s g m 0 E) x ≤ (2*m-12*g*variance s)⁻¹ := by
  let j : E := ⟨0,hE⟩
  have hp := partition_pos hs hg m 0 E
  have he (i : E) : pair (finiteLaw s g m 0 E) i.val =
      mixed s g m 0 i j / partition s g m 0 E := by
    have h := law_moment s g m 0 E ![i.val,0]
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,moment,obs] at h
    simpa [pair,mixed,replace,i.property,hE,j,mul_comm] using h
  rw [← E.sum_coe_sort]
  simp_rw [he]
  rw [← Finset.sum_div,div_le_iff₀ hp,le_inv_mul_iff₀ (by linarith)]
  exact column_sum hs hg m j

end
end Griffiths

theorem high_mass {s g m : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g)
    (hm : 6*g*variance s < m) : FiniteSusceptibility s g m := by
  obtain ⟨P,hP⟩ := free_exists hs hg m
  have hp := free_pairs hs hg hP
  refine ⟨P,hP,hp,summable_of_sum_le (fun z => (hp z).2) (c := (2*m-12*g*variance s)⁻¹)
    (fun E => ?_)⟩
  refine le_of_tendsto (tendsto_finsetSum E (fun z _ => (free_pair_limit hs hg hP z).2)) ?_
  filter_upwards [SpinStates.eventually_subset E] with r hr
  have hz : (0:Site) ∈ cube r := SpinTemper.mem_cube.mpr fun _ => by simp
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hr (fun z _ _ => ?_))
    (Griffiths.finite_row hs hg hm hz)
  simpa [pair,Fin.prod_univ_two] using
    ((finite_correlation (m := m) hs hg le_rfl (cube r)).2 2 ![0,z]).2

end ConformalQFT.Lattice
