import ConformalPhi4.Point.BareDifference

/-! §7 引理 amplitude，在以零为中心的整个闭块内。
同一条轨道上选择每个点的代表，振幅和差分同时成立。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit.PointCase
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp
open Dynamics.Frame
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {ν : Law}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P}
abbrev Cell := {z : R3 // z.ofLp ∈ cube Δ₀.pos}

structure FieldPath (F : Dynamics.Frame A g m C B) (z : Cell) where
  v : ℕ → A.RealV
  site : ∀ n, OnSite A g m n z (v n)
  odd : ∀ n, oddMark (v n)
  step : ∀ n, v (n+1) = F.freeR n (v n)

lemma field_path (F : Dynamics.Frame A g m C B) (z : Cell) : Nonempty (FieldPath F z) := by
  obtain ⟨u,hu,hp,_⟩ := F.wick_spare (y := Δ₀) rfl z.property .linear 0
  let v : ℕ → A.RealV := Nat.rec u (fun i w => F.freeR i w)
  have hv (n) : v (n+1) = F.freeR n (v n) := rfl
  refine ⟨⟨v,fun n => ⟨z.property,?_⟩,?_,hv⟩⟩
  · induction n with
    | zero => exact hu
    | succ n ih =>
      rw [hv,F.free_formula,ih,Initial.propagate,source_empty,Nat.zero_add,BMS.Projection.rename_apply]
  intro n
  induction n with
  | zero => exact hp
  | succ n ih => rw [hv]; exact F.odd_advance n _ ih

variable (d : PointCase F U ν) {z y : Cell}

lemma diff_odd (v : FieldPath F z) (w : FieldPath F y) (i : ℕ) :
    oddMark (v.v i - w.v i) := by
  have h := (v.odd i).sub_smul (w.odd i) 1
  simpa only [one_smul] using h

lemma diff_step (v : FieldPath F z) (w : FieldPath F y) (i : ℕ) :
    v.v (i+1) - w.v (i+1) = F.freeR i (v.v i - w.v i) := by
  rw [v.step,w.step]
  have lin {X : Type} [AddCommGroup X] [Module ℝ X] (T : X →ₗ[ℝ] X) (x y : X) :
      T (x-y) = T x - T y := map_sub T x y
  have h := lin (X := A.RealV) (F.freeR i) (v.v i) (w.v i)
  with_reducible exact h.symm

include d in
lemma diff_decay (v : FieldPath F z) (w : FieldPath F y) (i : ℕ) :
    A.combined (v.v i - w.v i).val ≤ (1 + readPrice P .linear) *
      (pointRem P ε ^ i * (initialPrice A * ‖z.val-y.val‖)) := by
  obtain ⟨K,hK,h⟩ := d.detector_half
  have ht (n : ℕ) := h n (v.site n) (w.site n)
  have he := d.fast_decay (v := fun n => v.v n - w.v n) (diff_odd v w) (diff_step v w)
    (mul_nonneg (norm_nonneg _) hK) ht i
  have hi : A.combined (v.v 0 - w.v 0).val ≤ initialPrice A * ‖z.val-y.val‖ := by
    refine F.bare_difference (i := 0) rfl z.property y.property ?_
    rw [Submodule.coe_sub,Submodule.coe_sub,(v.site 0).2,(w.site 0).2]
    rfl
  have hp : 0 ≤ pointRem P ε := (add_nonneg d.gap.1.hn d.gap.1.dn).trans d.gap.2
  exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (pow_nonneg hp i))
    (add_nonneg zero_le_one (readPrice_pos _ _).le))

def diffPrice (A : D.Dynamics P ε) :=
  (1 + readPrice P .linear) * initialPrice A / ε^2

lemma diffPrice_nn (A : D.Dynamics P ε) : 0 ≤ diffPrice A :=
  div_nonneg (mul_nonneg (add_nonneg zero_le_one (readPrice_pos _ _).le)
    (initialPrice_nn _)) (sq_nonneg _)

include d in
theorem field_difference (v : FieldPath F z) (w : FieldPath F y) (i : ℕ) :
    Anchored.size (v.v i - w.v i).val ≤
      diffPrice A * ‖z.val-y.val‖ * pointRem P ε ^ i := by
  have ht := (le_max_right (Anchored.starNorm (v.v i - w.v i).val)
    (ε^2 * Anchored.size (v.v i - w.v i).val)).trans (d.diff_decay v w i)
  have hp := A.S.small.range.1
  rw [diffPrice,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [ht]

include d in
theorem cell_amplitude :
    ∃ K ≥ (0:ℝ), ∃ v : ∀ z : Cell, FieldPath F z,
      (∀ z n, Anchored.size ((v z).v n).val ≤ K * ((P.L:ℝ)^(-scalingDimension ε))^n) ∧
      ∀ z y n, Anchored.size ((v z).v n - (v y).v n).val ≤
        diffPrice A * ‖z.val-y.val‖ * ((P.L:ℝ)^(-(scalingDimension ε+1)+2*Abstract.η))^n := by
  let v := fun z => Classical.choice (field_path F z)
  let o : Cell := ⟨0,Projection.origin_cube⟩
  obtain ⟨K,hK,h⟩ := d.amplitude
  obtain ⟨R,hR,hr⟩ := position_bound P
  have hd := diffPrice_nn A
  refine ⟨diffPrice A * R + K,by positivity,v,fun z n => ?_,
    fun z y n => d.field_difference (v z) (v y) n⟩
  obtain ⟨u,hu,hh⟩ := h n
  have he : ((v o).v n).val = u := Subtype.ext (((v o).site n).2.trans hu.symm)
  have hz : ‖z.val-o.val‖ ≤ R := by simpa [position,o] using hr 0 z.val z.property
  have hq : pointRem P ε ≤ (P.L:ℝ)^(-scalingDimension ε) := by
    refine (point_separation P ε).trans ?_
    rw [(rates P ε).1,Abstract.shell]
    exact div_le_self (by positivity) (by norm_num)
  have hp : 0 ≤ pointRem P ε := (add_nonneg d.gap.1.hn d.gap.1.dn).trans d.gap.2
  have h₁ := d.field_difference (v z) (v o) n
  rw [Submodule.coe_sub,he] at h₁
  have h₂ := map_add_le_add Anchored.size (((v z).v n).val-u) u
  rw [sub_add_cancel] at h₂
  rw [add_mul]
  exact h₂.trans (add_le_add (h₁.trans (by gcongr)) hh)

end
end ConformalPhi4.Limit.PointCase
