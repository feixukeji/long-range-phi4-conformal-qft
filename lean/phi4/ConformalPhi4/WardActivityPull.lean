import ConformalPhi4.WardActivityAlgebra
import ConformalPhi4.BMSRegulatorScale

/-! Block restriction and geometric rescaling preserve the nine-derivative activity class. -/
open MeasureTheory Filter Topology Finset
open scoped Pointwise InnerProductSpace ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}
  (hL : Odd L) (hXZ : ∀ x ∈ X, up (L := L) x ∈ Z) (d : ℝ)

lemma continuous_restrictField (h : X ⊆ Z) :
    Continuous (restrictField (hσ := hσ) h) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun x => ?_
  exact (PiLp.continuous_apply 2 _ (⟨x.val,h x.property⟩ : Z)).comp continuous_subtype_val

lemma direction_restrictField (h : X ⊆ Z) (φ : Field σ hσ Z) :
    directionNorm σ hσ X (restrictField h φ) ≤ directionNorm σ hσ Z φ := by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  rintro ⟨x,a⟩ _
  apply (ContinuousMap.norm_le _ (apply_nonneg _ _)).mpr
  intro y
  change |fieldTrace (restrictField h φ) x a y.val| ≤ _
  rw [trace_restrictField h φ x a y.property]
  exact trace_le_direction _ _ _ y.property

private lemma l2_square (x : Blk) (u : BlockL2 x) :
    ‖u‖^2 = ∫ y in cb x, u y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem continuous_shrinkL2 (x : Blk) : Continuous (shrinkL2 hL x) := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL.pos
  refine ((shrinkL2 hL x).mkContinuous (Real.sqrt ((L:ℝ)^3)) ?_).continuous
  intro u
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (by positivity),
    l2_square,l2_square]
  have he : (∫ y in cb x, shrinkL2 hL x u y ^ 2) = ∫ y in cb x, u ((L:ℝ)⁻¹ • y)^2 :=
    integral_congr_ae ((shrinkL2_ae hL x u).mono fun _ h => congrArg (· ^ 2) h)
  rw [he, Measure.setIntegral_comp_smul_of_pos (volume : Measure E3) (fun y => u y^2) _
    (inv_pos.mpr hl)]
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_pow,inv_inv,smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_set (Lp.memLp u).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hy => shrink_cb hL x hy)

theorem continuous_shrinkField : Continuous (shrinkField (hσ := hσ) hL d hXZ) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun x => ?_
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun a => ?_
  have h : Continuous (fun φ : Field σ hσ Z =>
      (φ.val.ofLp ⟨up (L := L) x.val,hXZ x.val x.property⟩).ofLp a) :=
    (PiLp.continuous_apply 2 _ a).comp
      ((PiLp.continuous_apply 2 _ (⟨_,hXZ x.val x.property⟩ : Z)).comp continuous_subtype_val)
  exact (continuous_const (y := (L:ℝ)^(-d - order a.val))).smul ((continuous_shrinkL2 hL x.val).comp h)

theorem trace_shrinkField (φ : Field σ hσ Z) (x : X) (a : {a // a ∈ mi 2}) :
    Set.EqOn (fieldTrace (shrinkField hL d hXZ φ) x a)
      (fun y => (L:ℝ)^(-d - order a.val) *
        fieldTrace φ ⟨_,hXZ x.val x.property⟩ a ((L:ℝ)⁻¹ • y)) (cube x.val.pos) := by
  let u := fun x : X => (⟨_,hXZ x.val x.property⟩ : Z)
  apply trace_unique (fieldHasTraces (shrinkField hL d hXZ φ))
    (t' := fun x a y => (L:ℝ)^(-d - order a.val) *
      fieldTrace φ (u x) a ((L:ℝ)⁻¹ • y))
  refine ⟨fun v b => ?_,fun v w b y hv hw => ?_⟩
  · have ht := (fieldHasTraces φ).1 (u v) b
    refine ⟨continuousOn_const.mul (ht.1.comp (continuous_const_smul _).continuousOn
      fun y hy => shrink_cube hL v.val ⟨y,hy,rfl⟩),?_⟩
    let c := (L:ℝ)^(-d - order b.val)
    let f := (φ.val.ofLp (u v)).ofLp ⟨b.val,mem_mi.mpr ((mem_mi.mp b.property).trans hσ)⟩
    exact ((((shrink_qmp hL v.val).ae_eq ht.2).trans (shrinkL2_ae hL v.val f).symm).const_smul c).trans
      (Lp.coeFn_smul c (shrinkL2 hL v.val f)).symm
  · exact congrArg ((L:ℝ)^(-d - order b.val) * ·)
      ((fieldHasTraces φ).2 (u v) (u w) b _ (shrink_cube hL v.val ⟨y,hv,rfl⟩)
        (shrink_cube hL w.val ⟨y,hw,rfl⟩))

theorem direction_shrinkField (φ : Field σ hσ Z) :
    directionNorm σ hσ X (shrinkField hL d hXZ φ) ≤ (L:ℝ)^(-d) * directionNorm σ hσ Z φ := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL.pos
  have hp := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) (-d)) (apply_nonneg (directionNorm σ hσ Z) φ)
  apply Seminorm.finset_sup_apply_le hp
  rintro ⟨x,a⟩ _
  apply (ContinuousMap.norm_le _ hp).mpr
  intro y
  change |fieldTrace (shrinkField hL d hXZ φ) x a y.val| ≤ _
  rw [trace_shrinkField hL hXZ d φ x a y.property,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hl (sub_le_self _ (Nat.cast_nonneg _)))
    (trace_le_direction φ _ _ (shrink_cube hL x.val ⟨_,y.property,rfl⟩))
    (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem Regular.restrict {f : Field σ hσ X → ℂ} (hf : Regular f) (h : X ⊆ Z) :
    Regular (fun φ : Field σ hσ Z => f (restrictField h φ)) :=
  hf.pull ⟨_,continuous_restrictField h⟩ (fun φ hφ => (direction_restrictField h φ).trans hφ)

theorem Regular.shrink {f : Field σ hσ X → ℂ} (hf : Regular f) (hd : 0 ≤ d) :
    Regular (fun φ : Field σ hσ Z => f (shrinkField hL d hXZ φ)) := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL.pos
  refine hf.pull ⟨_,continuous_shrinkField hL hXZ d⟩ (fun φ hφ => ?_)
  exact (direction_shrinkField hL hXZ d φ).trans
    (mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr hd)) (apply_nonneg _ _) hφ)

end
end ConformalPhi4.BMS
