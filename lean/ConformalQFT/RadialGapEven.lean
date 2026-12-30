import ConformalQFT.RadialGapProjection

/-! Contraction modulo the sum of the two fixed subspaces, with the
same frame and starting layer as in the scalar estimate. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics Dynamics.Frame FSp
open BMS.Projection BMS.Reality Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {i j : Fin 3} {v : A.RealV}

lemma free_fixed (F : Dynamics.Frame A g m C B) (k : ℕ) (hv : Mirror.Symmetric i v.val.val) :
    Mirror.Symmetric i (F.freeR k v).val.val := by
  change Mirror.Symmetric i ((F.step k).central v.val).val
  obtain ⟨o,hf,_⟩ := (F.step k).realize v.val
  have hw : Mirror.Symmetric i (fun X => A.representative v.val X) := by rw [rep_eq]; exact hv
  rw [Operators.central,LinearMap.comp_apply,move_val,hf,o.free_eq]
  exact (Mirror.marked o.line A.local_est (F.critical.adm k) o.bulk (rep_support v.val) hw).relabel

lemma even_iff (v : A.RealV) : Parity A 1 v.val.val ↔ A.realEven v = v := parity_iff v false

lemma low_even (hv : v ∈ low A j) : A.realEven v = v := by
  unfold low at hv
  induction hv using Submodule.span_induction with
  | mem w hw => exact (even_iff w).mp hw.1
  | zero => exact map_zero _
  | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  | smul _ _ _ h => rw [map_smul, h]

lemma free_low (F : Dynamics.Frame A g m C B) (k : ℕ) (hv : v ∈ low A j) :
    F.freeR k v ∈ low A j := by
  have h : low A j ≤ (low A j).comap (F.freeR k) := by
    refine Submodule.span_le.mpr fun u hu => ?_
    change F.freeR k u ∈ low A j
    exact Submodule.subset_span ⟨(even_iff _).mpr
      (by rw [← F.free_parity, (even_iff u).mp hu.1]),
      hu.2.imp (free_fixed F k) (free_fixed F k)⟩
  exact h hv

def evenFactor (P : Plan N) (ε : ℝ) :=
  (P.L:ℝ)^(-(2*scalingDimension ε + 2 - 2*Abstract.η))

lemma factor_pos (P : Plan N) (ε : ℝ) : 0 < evenFactor P ε :=
  Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _

lemma loss_le (d : Limit.PointCase F U ν) : evenLoss P B ε ≤ evenFactor P ε := by
  have hh : 0 < evenHeight P C B :=
    (columnPrice_pos P C B .square).trans_le (le_max_left _ _)
  have he := A.S.small.range.1
  have hs : evenLoss P B ε ≤ evenRem P := by
    have h := d.gaps.2.2.2.2
    linarith only [h, mul_pos hh he]
  refine hs.trans (Real.rpow_le_rpow_of_exponent_le P.L1.le ?_)
  unfold scalingDimension
  linarith

theorem even_step (d : Limit.PointCase F U ν) (hj : j ≠ 0) (k : ℕ)
    (hv : A.realEven v = v) :
    ∃ w ∈ low A j, A.combined (F.freeR k v - w).val ≤ evenFactor P ε * A.combined v.val := by
  obtain ⟨w,hw,he⟩ := projected_low F hj k v
  refine ⟨w,hw,?_⟩
  have h₁ : A.combined (centerMain (F.step k) v.val - w.val) ≤
      2 * Dynamics.evenRate P ε * A.combined v.val := by
    obtain ⟨o,_,ho⟩ := (F.step k).realize v.val
    have hp : Parity A 1 (values (A.representative v.val)) := by
      rw [show values (A.representative v.val) = v.val.val from rep_eq _]
      exact (even_iff v).mpr hv
    obtain ⟨hf,ht⟩ := Volume.even_at F.large F.small.1.1 F.small.1.2 A g m F.critical k _ _
      (marked_input v.val) hp Δ₀ (Finset.mem_singleton_self _) 0 origin_cube (origin_center P.odd)
      o.K o.line
    refine transfer_cost v.val _ (o.line.bare - A.partTwo g m k v.val) ?_
      (Dynamics.evenRate_pos P ε).le hf ht F.small
    rw [Submodule.coe_sub,main_val (F.step k) ho,he,map_sub]
  have h₂ : A.combined (w.val - w.val) ≤
      (unitSwap P + swapPrice P .square + swapPrice P .fourth)*ε*A.combined v.val := by
    rw [sub_self, combined_zero]
    have := unitSwap_pos P
    have := swapPrice_pos P .square
    have := swapPrice_pos P .fourth
    have := A.S.small.range.1
    have := combined_nn v.val
    positivity
  exact (chain_cost (F.step k) F.small h₁ h₂).trans
    (mul_le_mul_of_nonneg_right (loss_le d) (combined_nn v.val))

theorem even_evolved (d : Limit.PointCase F U ν) (hj : j ≠ 0) (n k : ℕ)
    (hv : Parity A 1 v.val.val) :
    ∃ u : A.RealV, A.realEven u = u ∧ evolved F n v k - u ∈ low A j ∧
      A.combined u.val ≤ evenFactor P ε ^ k * A.combined v.val := by
  induction k with
  | zero =>
    refine ⟨v, (even_iff v).mp hv, ?_, by simp⟩
    rw [evolved, sub_self v]
    exact (low A j).zero_mem
  | succ k ih =>
    obtain ⟨u,hu,he,hb⟩ := ih
    obtain ⟨w,hw,hc⟩ := even_step d hj (n+k) hu
    refine ⟨F.freeR (n+k) u - w, ?_, ?_, hc.trans ?_⟩
    · rw [map_sub A.realEven _ w, ← F.free_parity, hu, low_even hw]
    · rw [evolved, sub_sub_eq_add_sub _ (F.freeR (n+k) u) w,
        add_sub_right_comm _ w (F.freeR (n+k) u), ← map_sub (F.freeR (n+k)) _ u]
      exact (low A j).add_mem (free_low F _ he) hw
    · rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (factor_pos P ε).le

theorem even_last (d : Limit.PointCase F U ν) (hj : j ≠ 0) (n k : ℕ)
    (hv : Parity A 1 v.val.val) :
    ∃ u : A.RealV, evolved F n v (k+1) - u ∈ low A j ∧
      Spare u.val (2*C * ((evenFactor P ε ^ k * A.combined v.val) / ε^2)) := by
  obtain ⟨u,_,he,hb⟩ := even_evolved d hj n k hv
  refine ⟨F.freeR (n+k) u, ?_, (F.free_spare d.ctx.cp d.ctx.step _ _).mono
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two d.ctx.cp.le))⟩
  · rw [evolved, ← map_sub (F.freeR (n+k)) _ u]
    exact free_low F _ he
  · rw [le_div_iff₀ (pow_pos A.S.small.range.1 2), mul_comm]
    exact (le_max_right _ _).trans hb

end
end ConformalQFT.Radial.Mark
