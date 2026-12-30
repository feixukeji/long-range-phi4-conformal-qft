import ConformalPhi4.UV.Coupling.Uniform

/-! 十阶完整范数控制九阶的任意混合方向。若样本位移较大，
用两个端点本身的界替代带位移因子的界。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling JetN
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {h κ B : ℝ} {j : ℕ}
local notation "V" => BMS.Field σ hσ X
local notation "q" => directionNorm σ hσ X

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
lemma tested_ten (hf : ContDiff ℝ 10 f) (hj : j < 10) (x : E)
    (v : Fin j → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (s • x) v)
      (iteratedFDeriv ℝ (j+1) f (t • x) (Fin.cons x v)) t := by
  have h₁ := (hf.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast hj)) (t • x)
  let T := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℂ v
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have h₂ : HasDerivAt (fun s : ℝ => s • x) x t := by
    have h := L.hasDerivAt (x := t)
    simp [L] at h
    exact h
  have h₃ := T.hasFDerivAt.comp_hasDerivAt t (h₁.hasFDerivAt.comp_hasDerivAt t h₂)
  rw [iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons]
  exact h₃

end

lemma translated_ten {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (hf : ContDiff ℝ 10 f) (hj : j < 10) (x d : E) (v : Fin j → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (x+s • d) v)
      (iteratedFDeriv ℝ (j+1) f (x+t • d) (Fin.cons d v)) t := by
  have he := tested_ten (f := fun y => f (x+y))
    (hf.comp (contDiff_const.add contDiff_id)) hj d v t
  simpa only [iteratedFDeriv_comp_add_left] using he


lemma sharp_ten (K : Order.Activity 10 σ hσ X) (hh : 0 < h) (hB : 0 ≤ B)
    (hK : Order.fieldNorm 10 h κ K ≤ ENNReal.ofReal B) (x : V) (hj : j ≤ 10) :
    sharp q (iteratedFDeriv ℝ j K x) ≤
      ENNReal.ofReal ((h^j / j.factorial)⁻¹ * (B * largeReg κ x)) := by
  have hp : ENNReal.ofReal (largeReg κ x) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hf : Order.fieldJet 10 h K x ≤ ENNReal.ofReal (B * largeReg κ x) := by
    rw [ENNReal.ofReal_mul hB]
    exact (ENNReal.div_le_iff hp ENNReal.ofReal_ne_top).mp ((le_iSup
      (fun y => Order.fieldJet 10 h K y / ENNReal.ofReal (largeReg κ y)) x).trans hK)
  have hw : 0 < h^j / (j.factorial:ℝ) := by positivity
  have hs : ENNReal.ofReal (h^j / j.factorial) * sharp q (iteratedFDeriv ℝ j K x) ≤
      ENNReal.ofReal (B * largeReg κ x) := (single_le_sum (f := fun n =>
        ENNReal.ofReal (h^n / n.factorial) * sharp q (iteratedFDeriv ℝ n K x))
        (fun _ _ => zero_le) (mem_range.mpr (show j < 10+1 from Nat.lt_succ_of_le hj))).trans hf
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hw,
    mul_comm _ (ENNReal.ofReal (B * largeReg κ x)),← div_eq_mul_inv]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hw).ne')
    (Or.inl ENNReal.ofReal_ne_top),mul_comm]
  exact hs

lemma full_motion (K : Order.Activity 10 σ hσ X) (hh : 0 < h) (hk : 0 ≤ κ)
    (hB : 0 ≤ B) (hK : Order.fieldNorm 10 h κ K ≤ ENNReal.ofReal B) (hj : j < 10)
    (x y : V) (v : Fin j → V) (hv : ∀ i, q (v i) ≤ h)
    {r : ℝ} (hr : 0 < r) (hx : q (y-x) ≤ r) :
    ‖iteratedFDeriv ℝ j K y v - iteratedFDeriv ℝ j K x v‖ ≤
      r * jetPrice h B j * (largeReg κ x + largeReg κ y) := by
  let f := fun s : ℝ => iteratedFDeriv ℝ j K (x+s • (y-x)) v
  let w : Fin (j+1) → V := Fin.cons (y-x) v
  let R : Fin (j+1) → ℝ := Fin.cons r (fun _ => h)
  have hR (i) : 0 < R i := by cases i using Fin.cases <;> simp [R,hr,hh]
  have hw (i) : q (w i) ≤ R i := by
    cases i using Fin.cases
    · simpa [R,w] using hx
    · simpa [R,w] using hv _
  have hm (s) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      ‖deriv f s‖ ≤ r * jetPrice h B j * (largeReg κ x + largeReg κ y) := by
    rw [(translated_ten K.smooth hj x (y-x) v s).deriv]
    let z := x+s • (y-x)
    have hu := (Projection.sharp_scale q (iteratedFDeriv ℝ (j+1) K z) hR w hw).trans
      (mul_le_mul_of_nonneg_left (sharp_ten K hh hB hK z hj) zero_le)
    rw [← ENNReal.ofReal_mul (prod_nonneg fun i _ => (hR i).le)] at hu
    have hprod : ∏ i, R i = r * h^j := by simp [R,Fin.prod_univ_succ]
    rw [hprod] at hu
    have hp : 0 < largeReg κ z := Real.exp_pos _
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu).trans ?_
    unfold jetPrice
    have hz : largeReg κ z ≤ _ := reg_segment hk x y hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity :
      0 ≤ r * (h^j * ((h^(j+1) / ((j+1).factorial:ℝ))⁻¹ * B))))
    exact le_of_eq (by ring)
  have hu := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f)
    (fun s _ => (translated_ten K.smooth hj x (y-x) v s).differentiableAt) hm
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [f] using hu

def endPrice (h B : ℝ) (j : ℕ) := h^j * ((h^j / (j.factorial:ℝ))⁻¹ * B)

lemma full_bound (K : Order.Activity 10 σ hσ X) (hh : 0 < h) (hB : 0 ≤ B)
    (hK : Order.fieldNorm 10 h κ K ≤ ENNReal.ofReal B) (hj : j ≤ 10) (x : V)
    (v : Fin j → V) (hv : ∀ i, q (v i) ≤ h) :
    ‖iteratedFDeriv ℝ j K x v‖ ≤ endPrice h B j * largeReg κ x := by
  have he := (Projection.sharp_scale q (iteratedFDeriv ℝ j K x)
    (r := fun _ => h) (fun _ => hh) v hv).trans
    (mul_le_mul_of_nonneg_left (sharp_ten K hh hB hK x hj) zero_le)
  rw [prod_const,card_univ,Fintype.card_fin,← ENNReal.ofReal_mul (by positivity)] at he
  have hp : 0 < largeReg κ x := Real.exp_pos _
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he).trans_eq (by unfold endPrice; ring)

def mixedPrice (h B : ℝ) (j : ℕ) := max (endPrice h B j) (jetPrice h B j)

lemma full_diff (K : Order.Activity 10 σ hσ X) (hh : 0 < h) (hk : 0 ≤ κ) (hB : 0 ≤ B)
    (hK : Order.fieldNorm 10 h κ K ≤ ENNReal.ofReal B) (hj : j ≤ 9)
    (x y : V) (v : Fin j → V) (hv : ∀ i, q (v i) ≤ h) :
    ‖iteratedFDeriv ℝ j K y v - iteratedFDeriv ℝ j K x v‖ ≤
      min 1 (q (y-x)) * mixedPrice h B j * (largeReg κ x + largeReg κ y) := by
  have hx : 0 < largeReg κ x := Real.exp_pos _
  have hy : 0 < largeReg κ y := Real.exp_pos _
  rcases le_total 1 (q (y-x)) with hu|hu
  · rw [min_eq_left hu,one_mul,mixedPrice]
    refine (norm_sub_le _ _).trans ((add_le_add (full_bound K hh hB hK (by omega) y v hv)
      (full_bound K hh hB hK (by omega) x v hv)).trans ?_)
    rw [← mul_add,add_comm (largeReg κ y)]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  rw [min_eq_right hu,mixedPrice]
  suffices hmain : ‖iteratedFDeriv ℝ j K y v - iteratedFDeriv ℝ j K x v‖ ≤ q (y-x) * jetPrice h B j * (largeReg κ x + largeReg κ y) from
    hmain.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right ..) (apply_nonneg q _)) (by positivity))
  have hn := apply_nonneg q (y-x)
  have ht : Tendsto (fun r : ℝ => r * jetPrice h B j * (largeReg κ x + largeReg κ y))
      (𝓝[>] (q (y-x))) (𝓝 (q (y-x) * jetPrice h B j * (largeReg κ x + largeReg κ y))) :=
    (continuousWithinAt_id.mul continuousWithinAt_const).mul continuousWithinAt_const
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact full_motion K hh hk hB hK (by omega) x y v hv (hn.trans_lt hr) (le_of_lt hr)

end
end ConformalPhi4.Flow.FC.UV.Coupling
