import ConformalPhi4.Limit.Amplitude

/-! 常数投影的单块像及其对末端泛函的非退化性。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C K b c γ : ℝ} {A : D.Dynamics P ε} {n : ℕ}

def shapeV (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) : Data A := fun _ φ =>
  potential Set.univ ((((P.L:ℝ)^ε : ℝ) : ℂ) * (A.input g μ n).g)
    ((((P.L:ℝ)^((3+ε)/2) : ℝ) : ℂ) * (A.input g μ n).m) ((A.J.D.Cp : E3 → ℝ) 0) φ

def shape (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) : Data A :=
  fun X φ => if X = {origin 0} then Complex.exp (-shapeV A g μ n X φ) else 0

lemma shape_single (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (n : ℕ) :
    Regular (shape A g μ n {origin 0}) ∧
      fieldNorm A.S.rg.h P.κ (shape A g μ n {origin 0}) ≤ 2 := by
  let X := ({origin 0} : Finset Blk)
  have hx := (center_poly P 0).2
  have hv := (A.local_est.stability X 0 hx (blockRegion X) (region_meas _)
    (Set.Subset.refl _) _ _ (hc.couplings he n)).2.2
  rw [potential_full] at hv
  have eq : shape A g μ n X = fun φ => Complex.exp (-shapeV A g μ n X φ) := by
    funext φ; rw [shape,if_pos rfl]
  rw [eq]
  refine ⟨((A.trace_bound hx).potential_regular MeasurableSet.univ _ _ _).neg.exp,
    fieldNorm_le_of_jet fun φ => ?_⟩
  have hq : 0 ≤ quarticOn (blockRegion X) φ := sum_nonneg fun _ _ =>
    integral_nonneg fun _ => by positivity
  have hu : Real.exp (-(D.center P.L ε/4) * quarticOn (blockRegion X) φ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num))) hq)
  have hr : 1 ≤ largeReg P.κ φ := Real.one_le_exp (mul_nonneg P.κp.le
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))
  refine (stableJet hv φ).trans (le_trans ?_ (le_mul_of_one_le_right zero_le
    (ENNReal.one_le_ofReal.mpr hr)))
  refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hu)).trans ?_
  simp [X]

lemma shape_large (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (n : ℕ) :
    large A 0 0 P.κ (shape A g μ n) ≤ ENNReal.ofReal (2 * base P) := by
  unfold large globalFieldNorm polymerNorm
  refine iSup_le fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let T := {Y : Finset Blk // IsPoly P.L 0 Y ∧ x.val ∈ Y}
  let f := fun Y : T => polymerWeight P.L 0 Y.val * fieldNorm A.S.rg.h P.κ (shape A g μ n Y.val)
  have hz (Y : T) (hy : Y.val ≠ {origin 0}) : f Y = 0 := by
    have e : shape A g μ n Y.val = fun _ => 0 := funext fun _ => if_neg hy
    simp [f,e,fieldNorm]
  change ∑ Y ∈ S, f Y ≤ _
  by_cases h : ∃ Y ∈ S, Y.val = {origin 0}
  · obtain ⟨Y,hy,heq⟩ := h
    rw [sum_eq_single_of_mem _ hy (fun Z _ h => hz Z (fun e => h (Subtype.ext (e.trans heq.symm))))]
    unfold f
    rw [heq]
    refine (mul_le_mul_of_nonneg_left (shape_single hc he n).2 zero_le).trans_eq ?_
    simp [polymerWeight,base,ENNReal.ofReal_mul,mul_comm]
  · rw [sum_eq_zero (fun Y hY => hz Y fun he => h ⟨Y,hY,he⟩)]; exact zero_le

theorem shape_vector (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (n : ℕ) : ∃ e : Center A, e.val = shape A g μ n ∧ normH e ≤ 2 := by
  have hb := shape_large hc he n
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have ht : Anchored P.L A.S.rg.h A.S.rg.t P.κ (origin 0) (shape A g μ n) := by
    refine ⟨fun X hx _ => if_neg (fun (e : X = {origin 0}) => hx (e.symm ▸ center_poly P 0)),
      fun X hx _ => if_neg (fun (e : X = {origin 0}) => hx (e.symm ▸ mem_singleton_self _)),fun X => ?_,hn,
      ne_top_of_le_ne_top hn (star_le_large A hs _ _)⟩
    by_cases h : X = {origin 0}
    · subst X; exact (shape_single hc he n).1
    rw [show shape A g μ n X = fun _ => 0 from funext fun _ => if_neg h]
    exact Regular.const _
  let e : Center A := ⟨_,ht⟩
  refine ⟨e,rfl,?_⟩
  apply le_of_mul_le_mul_right _ (base_pos P)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (base_pos P).le)).mp
  rw [← size_val]; exact hb

theorem shape_read (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hp : price P * ε ≤ Real.log 2)
    (ht : Terminal A g μ C (n+1)) (hC : C*ε ≤ 1/4)
    {e : Center A} (heq : e.val = shape A g μ n) :
    1/4 ≤ read A g μ (n+1) e := by
  let X := ({origin 0} : Finset Blk)
  let z := shapeV A g μ n X 0
  have ha (t : ℝ) (h : t ≤ 2) : (P.L:ℝ)^t ≤ (P.L:ℝ)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le P.L1.le h
  have hr : RealInput P.L 0 (A.input g μ n) := A.S.rg.real_input _
  have hz : conj z = z := potential_conj
    (by rw [map_mul,Complex.conj_ofReal,Complex.conj_eq_iff_im.mpr hr.1])
    (by rw [map_mul,Complex.conj_ofReal,Complex.conj_eq_iff_im.mpr hr.2.1]) _ _
  have hz' : z.re ≤ Real.log 2 := by
    have h := price_bound hc he n (by positivity) (ha ε (by linarith [A.S.small.range.2]))
      (by positivity) (ha ((3+ε)/2) (by linarith [A.S.small.range.2])) (Cp_bound A) X
    refine (Complex.re_le_norm _).trans (h.trans ?_)
    simpa [X] using hp
  have hlow : 1/2 ≤ Real.exp (-z.re) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr hz').trans_eq
      (Real.exp_log (by norm_num)))
  have hh : 1/2 ≤ (hole A g μ (n+1) X).re := by
    have h := (Complex.abs_re_le_norm _).trans (ht.close X (center_poly P 0).2)
    simp only [Complex.sub_re,Complex.one_re,show X.card = 1 from card_singleton _,pow_one] at h
    linarith [(abs_le.mp h).1]
  unfold read terminal
  rw [heq,tsum_eq_single X (fun Y hy => by rw [shape,if_neg hy,zero_mul]),
    shape,if_pos rfl]
  change 1/4 ≤ (Complex.exp (-z) * _).re
  rw [← Complex.conj_eq_iff_re.mp hz,← Complex.ofReal_neg,← Complex.ofReal_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact (by norm_num : (1:ℝ)/4 = 1/2 * (1/2)).trans_le
    (mul_le_mul hlow hh (by norm_num) (Real.exp_pos _).le)

set_option maxHeartbeats 900000 in
theorem project_shape (g μ : ℝ) (n : ℕ) (w : Center A) (hw : RealMark A w.val) :
    relabelRemainder P.L 0 1 (constantTerm A g μ n w.val) =
      (amplitude A g μ n w.val).re • shape A g μ n := by
  funext X φ
  rw [Pi.smul_apply,Pi.smul_apply,Complex.real_smul,
    Complex.conj_eq_iff_re.mp (amplitude_real A g μ n hw)]
  by_cases h : X = {origin 0}
  · subst X
    rw [relabelRemainder,dif_pos (center_poly P 0),shape,if_pos rfl,constantTerm,
      if_pos (isPoly_blockAtLayer P.odd.pos (center_poly P 0))]
    congr 2
    unfold constantTerm.coarsePotentialAll
    have hm : origin 1 ∈ ({origin 0} : Finset Blk).image (blockAtLayer 1) := by rw [image_singleton]; exact mem_singleton_self _
    rw [sum_eq_single_of_mem _ hm (fun l hl h => False.elim (h (by rw [image_singleton] at hl; exact mem_singleton.mp hl))),dif_pos hm]
    apply congrArg Neg.neg
    exact layer_potential (center_poly P 0).2 1 _ _ _ φ
  rw [shape,if_neg h,mul_zero,relabelRemainder]
  split
  next hx =>
    have hi := center_input w
    have ho : X.image (blockAtLayer 1) ≠ {origin 1} := by
      intro he
      apply h
      rw [← image_blockAtLayer_image hx.2 1,he,image_singleton]; rfl
    have hv := constant_off hi g μ n ho (layerFieldEquiv hx.2 1 φ)
    unfold values at hv
    rwa [Dynamics.rep_eq] at hv
  · rfl

end
end ConformalPhi4.Limit
