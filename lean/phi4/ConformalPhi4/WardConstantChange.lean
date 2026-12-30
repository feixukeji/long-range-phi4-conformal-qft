import ConformalPhi4.WardCenterUnit

/-! Field norm cost of replacing the scalar column by the canonical unit. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Wick
variable (H : A.Critical g m) (hr : A.WickReady)
  (j : Power) {z : E3} (hy : y.lev = 0) (hz : z ∈ cube y.pos)

def fieldChange (P : Plan N) := 32 * Weights.factor P.CL P.cL * P.A

theorem fieldChange_pos (P : Plan N) : 0 < fieldChange P := by
  have h := (Weights.factor_bounds P.CL P.clp).1
  have ha := P.Ap
  unfold fieldChange; positivity

include H hr hy in
theorem Critical.gap_field (k : ℕ) :
    fieldNorm A.S.rg.h P.κ (fun φ => A.physicalWeight g m (k+1) y φ - A.preWeight g m k y φ)
      ≤ ENNReal.ofReal (fieldChange P * ε) := by
  let X : Finset Blk := {y}
  have hx : ∀ l ∈ X, l.lev = 0 := by simpa [X] using hy
  let Y := X.image (blockAtLayer 1)
  let V := Weights.gap (X := Y) A.J.M (A.input g m k)
  have hs := (P.est ε ⟨A.S.small.range.1,A.S.small.bms⟩ _ A.S.range A.J.D A.J.M).2.1
  have he := Weights.estimates A.local_est hs P.κp.le A.alpha_nonneg
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (H.adm k) (l := blockAtLayer 1 y) rfl
    P.clp A.S.pos (A.S.range.2.trans hr.2.2) hr.2.1
  have hY : ∀ l ∈ Y, l.lev = 1 := by simp [Y,blockAtLayer]
  have ht := A.trace_bound hY
  have hv : Regular V := ((ht.potential_regular MeasurableSet.univ _ _ _).neg.exp).sub
    (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hve : (fun φ => A.physicalWeight g m (k+1) y φ - A.preWeight g m k y φ) =
      V ∘ layerFieldEquiv hx 1 := by
    funext φ
    simp only [V,Weights.gap,Weights.nextV,Projection.coarse,Function.comp_apply,layer_potential,
      H.next_eq k,A.next]
    rfl
  rw [hve,layerFieldEquiv_fieldNorm hx 1 _ _ (hv.fixed.smooth 0)]
  have hb : fieldNorm A.S.rg.h P.κ V ≤ ENNReal.ofReal
      (32 * (Weights.factor P.CL P.cL * D.center P.L ε)) := by
    unfold V Y X
    rw [image_singleton]
    exact he.1
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold fieldChange
  linarith only [mul_le_mul_of_nonneg_left A.S.range.2 (Weights.factor_bounds P.CL P.clp).1.le]

def fieldSwap (P : Plan N) :=
  (P.L:ℝ)^5 * (2^8*(432*((P.CL+P.A)*P.A^(1/2:ℝ)))) + (P.L:ℝ)^5 * fieldChange P

lemma fieldSwap_pos (P : Plan N) : 0 < fieldSwap P := by
  have hL := zero_lt_one.trans P.L1
  have hc := P.Cp
  have ha := P.Ap
  have hf := fieldChange_pos P
  unfold fieldSwap; positivity

include H hr in
theorem Critical.unit_field {u w : A.V Δ₀}
    (hu : A.IsUnit g m (k+1) u) (hw : w.val = A.Pure Δ₀ (A.preWeight g m k))
    (hs : UnitsSmall P ε) :
    Anchored.size (u-w) ≤ fieldSwap P * ε^(1/2:ℝ) := by
  obtain ⟨K,hK,he⟩ := hu
  have h₀ := single_poly P.L (i := 0) (y := Δ₀) rfl
  obtain ⟨u',v,hu',hv,hf,_⟩ := H.unit_estimate hr.2.2 hs h₀
    (by simp) (mem_singleton_self _) hK
  have he' : u' = u := Subtype.ext (hu'.trans he.symm)
  subst u'
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₁ := P.Ap
  have h₂ := P.Cp
  have h₃ := fieldChange_pos P
  have hw₀ : polymerWeight P.L 0 {Δ₀} = ENNReal.ofReal ((P.L:ℝ)^5) := by simp [polymerWeight]
  rw [show u-w = (u-v)+(v-w) by abel,fieldSwap,add_mul]
  refine (map_add_le_add _ _ _).trans (add_le_add ?_ ?_)
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    unfold unitCost unitField at hf
    rw [hw₀,← ENNReal.ofReal_mul (by positivity)] at hf
    exact hf.trans_eq (by congr 1; ring)
  · have hd : ε ≤ ε^(1/2:ℝ) := (Real.rpow_one ε).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    have h (X) (_ : IsPoly P.L 0 X) (hn : X ≠ {Δ₀}) : (v-w).val X = fun _ => 0 := by
      change v.val X - w.val X = _
      rw [hv,hw]
      funext φ
      simp [BMS.Unit.pureWeight,Pure,hn]
    rw [Anchored.size_eq,mul_assoc,ENNReal.ofReal_mul (by positivity)]
    refine (single_cost (h := A.S.rg.h) (k := some P.κ) (p := 0) h).trans ?_
    have h₄ : (v-w).val {Δ₀} = fun φ =>
        A.physicalWeight g m (k+1) Δ₀ φ - A.preWeight g m k Δ₀ φ := by
      change v.val {Δ₀} - w.val {Δ₀} = _
      rw [hv,hw]
      have hj : BMS.Unit.pureWeight (A.physicalWeight g m (k+1)) {Δ₀} {Δ₀} =
          A.physicalWeight g m (k+1) Δ₀ := pure_at (A := A)
      rw [hj,pure_at]; rfl
    rw [hw₀,h₄]
    exact mul_le_mul_of_nonneg_left (H.gap_field hr rfl k) zero_le

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
