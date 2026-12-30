import ConformalPhi4.Point.Interval

/-! 在中心块中不要求标记本身有空间反射对称性。
中心块的小粗像全都相同，接触列恰为一条 Wick 一次列。 -/
open MeasureTheory Finset
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical FSp Volume BMS.Projection
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε g m C B : ℝ} {A : D.Dynamics P ε}
  {F : Frame A g m C B} {y : Blk} {i : ℕ}

lemma Critical.collect_single (H : A.Critical g m) (i : ℕ) (y : Blk) (z : E3) :
    EndPoint.contact A g m i {y} (wickData A g m i y z .linear) =
      wickData A g m i y z .linear := by
  obtain ⟨K,hK⟩ := H.represents i
  have hk : values (A := A) K = A.bulkInput g m i := hK
  rw [point_collect (mem_singleton_self y) A g m i hk,BMS.Unit.avoid_single,point_pure]

def oddMark (v : A.RealV) : Prop := Parity A (-1) v.val.val

lemma oddMark.sub_smul {v w : A.RealV} (h : oddMark v) (h' : oddMark w)
    (c : ℝ) : oddMark (v - c • w) := by
  intro X φ
  simp only [Submodule.coe_sub,Submodule.coe_smul_of_tower,Pi.sub_apply,Pi.smul_apply,
    h X φ,h' X φ,neg_one_mul,smul_neg,neg_sub_neg,neg_sub]

namespace Frame

theorem wick_odd (F : Frame A g m C B) (i : ℕ) : oddMark (F.wickVector .linear i) := by
  have h := physical_parity (F.vector_phys i .linear)
  simp only [Wick.Power.sign,Complex.ofReal_neg,Complex.ofReal_one] at h
  exact h

theorem odd_advance (F : Frame A g m C B) (i : ℕ) (v : A.RealV) (h : oddMark v) :
    oddMark (F.freeR i v) := by
  unfold oddMark
  rw [freeR_apply,Operators.central,LinearMap.comp_apply,move_val]
  exact EndPoint.pure_free F.critical (F.step i) _ (odd := true) h

lemma column_at_origin (F : Frame A g m C B) (u : PointCovers A g m i Δ₀ 0)
    (v : A.V Δ₀) :
    A.move (parent_origin P) (u.column v) =
      (∑ X ∈ Flow.sm P.L Δ₀, A.pointCoeff g m i v X) • (F.wickVector .linear (i+1)).val := by
  apply Subtype.ext
  rw [move_val,u.column_val,Submodule.coe_smul_of_tower,Finset.sum_smul]
  refine Finset.sum_congr rfl fun X hx => congrArg (_ • ·) ?_
  have he : Initial.nextRegion P.L X = {Δ₀} := by
    rw [Initial.nextRegion,cover,center_cover P.odd P.L180 hx,image_singleton]
    exact congrArg singleton (parent_origin P)
  rw [he,smul_zero,parent_origin,F.critical.collect_single]
  exact (F.vector (i+1) .linear).eq.symm

private lemma linear_residual {X : Type} [AddCommGroup X] [Module ℝ X]
    (L : X →ₗ[ℝ] X) (v x y : X) (a b t : ℝ) :
    L v - (b*a+t) • y = a • (L x - b • y) + (L (v-a • x) - t • y) := by
  rw [map_sub,map_smul,smul_sub,smul_smul,add_smul,mul_comm a b]
  abel

/-- 逐步分离主系数与余项，同时保留系数相对误差及余项的收缩率。 -/
theorem odd_split (F : Frame A g m C B) (hw : PointWide P)
    (i : ℕ) (v : A.RealV) (hv : oddMark v) (a : ℝ) :
    let b := Wick.rate P.L ε .linear
    let w := v - a • F.wickVector .linear i
    ∃ t : ℝ, |t - b*a| ≤ b/8 * A.combined w.val ∧
      A.combined (F.freeR i v - t • F.wickVector .linear (i+1)).val ≤
        columnPrice P C B .linear * ε * |a| + pointLoss P B ε * A.combined w.val := by
  intro b w
  obtain ⟨u⟩ := F.critical.point_covers F.ready F.units F.small (y := Δ₀) rfl origin_cube i
  have hh : oddMark w := hv.sub_smul (F.wick_odd i) _
  obtain ⟨_,_,_,h₁,h₂⟩ := u.transition F.critical F.small rfl w.property
    (F.step i) F.large origin_cube hw hh
  let t := ∑ X ∈ Flow.sm P.L Δ₀, A.pointCoeff g m i w.val X
  refine ⟨b*a+t,by rw [add_sub_cancel_left]; exact h₂,?_⟩
  have hr : A.combined (F.freeR i w - t • F.wickVector .linear (i+1)).val ≤
      pointLoss P B ε * A.combined w.val := by
    rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,← F.column_at_origin u w.val,
      freeR_apply,Operators.central,LinearMap.comp_apply,
      ← (A.move (parent_origin P)).map_sub ((F.step i).free w.val) (u.column w.val),
      combined_move]
    with_reducible exact h₁
  have hq : A.combined (F.freeR i (F.wickVector .linear i) -
      b • F.wickVector .linear (i+1)).val ≤ columnPrice P C B .linear * ε :=
    F.critical.vector_step F.ready (F.step i) (F.vector i .linear) (F.vector (i+1) .linear)
  have he : F.freeR i v - (b*a+t) • F.wickVector .linear (i+1) =
      a • (F.freeR i (F.wickVector .linear i) - b • F.wickVector .linear (i+1)) +
        (F.freeR i w - t • F.wickVector .linear (i+1)) :=
    by
    have eh := linear_residual (X := A.RealV) (F.freeR i) v (F.wickVector .linear i)
      (F.wickVector .linear (i+1)) a b t
    unfold w
    with_reducible exact eh
  rw [he,Submodule.coe_add,Submodule.coe_smul_of_tower]
  refine (combined_add _ _).trans (add_le_add ?_ hr)
  rw [combined_smul,Real.norm_eq_abs,mul_comm |a|]
  exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
