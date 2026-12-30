import ConformalQFT.BridgeLawSlopes

/-! The derivatives on lines assemble into a continuous linear map.
The line segment estimate gives the Fréchet derivative, and smoothness
follows by applying the argument to each coordinate derivative. -/
namespace ConformalQFT.Lattice.Bridge
open Filter Topology Set ConformalPhi4 Flow Flow.FC Classical
open scoped InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
set_option Elab.async false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : E3 → ℝ} {k : E3 → H}

def axis (i : Fin 3) : E3 := fun j => if i = j then 1 else 0

def differential (k : E3 → H) (x : E3) : E3 →L[ℝ] H :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).smulRight
    (velocity k x (axis i))

lemma differential_apply (k : E3 → H) (x v : E3) :
    differential k x v = ∑ i, v i • velocity k x (axis i) := by
  simp [differential]

variable [CompleteSpace H] (h : ContDiff ℝ ∞ F) (hk : ∀ x y, ⟪k x,k y⟫_ℝ = F (x-y))
include h hk

lemma differential_eq (x v : E3) : differential k x v = velocity k x v := by
  have h₁ (w : E3) : ⟪velocity k x w,differential k x v - velocity k x v⟫_ℝ = 0 := by
    rw [inner_sub_right,differential_apply,inner_sum]
    have he (A : E3 →L[ℝ] ℝ) : (∑ i, v i * A (-axis i)) = A (-v) := by
      have he := congrArg (fun z => A (-z)) (show (∑ i, v i • axis i) = v from (pi_eq_sum_univ v).symm)
      simpa only [map_neg,map_sum,map_smul,smul_eq_mul,mul_neg,Finset.sum_neg_distrib] using he
    simp only [real_inner_smul_right,velocity_pair h hk,first,he,sub_self]
  have h₂ (q : H) (hq : ∀ w, ⟪velocity k x w,q⟫_ℝ = 0) : ⟪differential k x v,q⟫_ℝ = 0 := by
    rw [differential_apply,sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left,hq,mul_zero]
  rw [← sub_eq_zero,← inner_self_eq_zero (𝕜 := ℝ),inner_sub_left,h₂ _ h₁,h₁,sub_zero]

lemma differential_cont : Continuous (differential k) := by
  unfold differential
  rw [← contDiff_zero (𝕜 := ℝ)]
  refine ContDiff.sum fun i _ => contDiff_const.smulRight ?_
  rw [contDiff_zero]
  exact feature_continuous (first_smooth (first_smooth h (axis i)) (-(axis i))).continuous
    (fun x y => velocity_pair h hk x y _ _)

lemma line_derivative (x v : E3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => k (x+s • v)) (differential k (x+t • v) v) t := by
  rw [differential_eq h hk]
  have hu : HasDerivAt (fun s : ℝ => k (x+t • v+s • v)) (velocity k (x+t • v) v) (t-t) := by
    rw [sub_self]; exact velocity_deriv h hk _ _
  simpa only [sub_smul,add_sub_cancel,add_assoc] using hu.comp_sub_const t t

lemma feature_deriv (x : E3) : HasFDerivAt k (differential k x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp ((differential_cont h hk).continuousAt
    (x := x)) c hc
  filter_upwards [Metric.ball_mem_nhds (0:E3) hδ] with v hv
  let g := fun t : ℝ => k (x+t • v) - t • differential k x v
  let q := fun t : ℝ => (differential k (x+t • v) - differential k x) v
  have hd (t : ℝ) : HasDerivAt g (q t) t := by
    have ht := (line_derivative h hk x v t).sub ((hasDerivAt_id' t).smul_const (differential k x v))
    rw [one_smul] at ht
    exact ht
  have hq (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖q t‖ ≤ c*‖v‖ := by
    have ht' : dist (x+t • v) x < δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt (mem_ball_zero_iff.mp hv)
    have hu := hb ht'
    rw [dist_eq_norm] at hu
    exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _))
  have ht := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hq
  simpa only [g,zero_smul,one_smul,sub_zero,add_zero,sub_right_comm _ (differential k x v)] using ht

theorem feature_smooth : ContDiff ℝ ∞ k := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing F k with
  | zero => rw [Nat.cast_zero,contDiff_zero]; exact feature_continuous h.continuous hk
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    refine ⟨differential k,?_,feature_deriv h hk⟩
    unfold differential
    refine ContDiff.sum fun i _ => contDiff_const.smulRight ?_
    exact ih (first_smooth (first_smooth h (axis i)) (-(axis i)))
      (fun x y => velocity_pair h hk x y _ _)

end
end ConformalQFT.Lattice.Bridge
