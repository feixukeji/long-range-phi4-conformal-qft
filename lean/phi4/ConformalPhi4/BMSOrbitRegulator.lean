import ConformalPhi4.BMSOrbitIsFlow

/-! 实际胞腔噪声的 B1 与 B1h；插入方向的尺度收缩。 -/
open Finset MeasureTheory
open scoped InnerProductSpace Pointwise
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
noncomputable section

theorem energy_subset {σ : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} (φ : Field σ hσ Z) (Y : Set E3) :
    (∑ z : Z, ∑ a : {a // a ∈ mi σ}, if a.val = 0 then 0 else
      ∫ y in Y ∩ cb z.val, ((φ.val.ofLp z).ofLp a y)^2) ≤ gradientEnergy φ := by
  unfold gradientEnergy
  refine sum_le_sum fun z _ => sum_le_sum fun a _ => ?_
  split_ifs
  · exact le_rfl
  let f := (φ.val.ofLp z).ofLp a
  have hf : ‖f‖^2 = ∫ y in cb z.val, f y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  exact (setIntegral_mono_set (Lp.memLp f).integrable_sq
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun _ h => h.2))).trans_eq hf.symm

namespace Orbit
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)

theorem regulator_le {X : Finset Blk} {i : ℕ} (hX : ∀ x ∈ X, x.lev = i) (φ : Sm) :
    largeReg (3*P.κ) (restrictSmooth O.S.par.σ O.S.rg.hσ X (O.scale i φ)) ≤
      Real.exp (∑ z ∈ X.image (up (L := P.L)), O.fldO.Q z φ / 2) := by
  let Z := X.image (up (L := P.L))
  have hZ (z : Blk) (hz : z ∈ Z) : z.lev = i + 1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simp [up,hX x hx]
  let ψ := restrictSmooth O.S.par.σ O.S.rg.hσ Z (O.scale (i+1) φ)
  have hg := gradientEnergy_shrink P.odd O.S.rg.hσ
    (fun x hx => mem_image_of_mem (up (L := P.L)) hx) hX hZ O.S.par.dφ ψ
  have h₁ : gradientEnergy (restrictSmooth O.S.par.σ O.S.rg.hσ X (O.scale i φ)) ≤
      (P.L:ℝ)^(1-2*O.S.par.dφ) * gradientEnergy ψ := by
    have h := hg.trans (mul_le_mul_of_nonneg_left (energy_subset ψ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hq : shrinkField P.odd O.S.par.dφ (X := X) (Z := Z)
        (fun _ hx => mem_image_of_mem _ hx) ψ = restrictSmooth O.S.par.σ O.S.rg.hσ X (O.scale i φ) := by
      unfold ψ
      erw [shrinkField_restrictSmooth P.odd O.S.par.dφ (X := X) (Z := Z)
        (σ := O.S.par.σ) (hσ := O.S.rg.hσ) (fun _ hx => mem_image_of_mem _ hx),O.lv_next]
      exact congrArg _ (unscale_lv O.S.par P.odd (O.scale i φ))
    erw [hq] at h
    exact h
  have h₂ : P.κ * gradientEnergy ψ = ∑ z ∈ Z, O.fldO.Q z φ := by
    apply Real.exp_injective
    rw [Real.exp_sum]
    exact largeReg_level O.S.par P.odd O.S.rg.hσ hZ φ
  have hc : 3 * (P.L:ℝ)^(1-2*O.S.par.dφ) ≤ 1/2 := by
    apply le_trans _ P.reg
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le P.L1.le ?_) (by norm_num)
    change 1 - 2 * scalingDimension e ≤ _
    unfold scalingDimension
    linarith [O.S.sm.range.2]
  have hn : 0 ≤ gradientEnergy ψ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs <;> first | exact le_rfl | exact sq_nonneg _
  unfold largeReg
  rw [Real.exp_le_exp, ← sum_div, ← h₂]
  have hk := P.κp
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 3*P.κ)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hk.le hn)]

theorem B1h (i : ℕ) : (O.noise i).RegBound fun X φ =>
    2 ^ X.card * Real.exp (∑ z ∈ X.image (up (L := P.L)), O.fldO.Q z φ / 2) := by
  intro X hX φ
  let A := X.biUnion (O.noise i).nr
  let r := restrictSmooth O.S.par.σ O.S.rg.hσ X
  let f (ζ : Sm) := jointReg O.S.par.κ O.S.par.α₀ (r ζ) (r (O.scale i φ))
  have he (ω : (O.noise i).Ω) :
      ∏ x ∈ X, O.fldO.Gh x ((O.noise i).fs A ω) φ = f (O.full i ω) := by
    unfold f r
    rw [O.full_restrict i ω A hX (fun x hx => subset_biUnion_of_mem _ hx)]
    exact (jointReg_level O.S.par P.odd O.S.rg.hσ hX _ _).symm
  obtain ⟨_,_,hi,_,_,hb⟩ := (O.local_est i).regulator X i hX (r (O.scale i φ))
  change Integrable f (O.law i) at hi
  change (∫ ζ, f ζ ∂O.law i) ≤ 2 ^ X.card * largeReg (3*P.κ) (r (O.scale i φ)) at hb
  rw [O.law_eq] at hi hb
  have hm := (O.full_meas i).aemeasurable (μ := (O.noise i).P)
  rw [integral_map hm hi.aestronglyMeasurable] at hb
  have hj := (integrable_map_measure hi.aestronglyMeasurable hm).mp hi
  change Integrable (fun ω => ∏ x ∈ X, O.fldO.Gh x ((O.noise i).fs A ω) φ) _ ∧ _
  constructor
  · simp_rw [he]
    exact hj
  · exact (integral_congr_ae (Filter.Eventually.of_forall he)).trans_le
      (hb.trans (mul_le_mul_of_nonneg_left (O.regulator_le hX φ) (by positivity)))

theorem B1 (i : ℕ) : (O.noise i).RegBound fun X φ =>
    2 ^ X.card * ∏ z ∈ X.image (up (L := P.L)), O.fldO.G z φ := by
  intro X hX φ
  obtain ⟨hi,hb⟩ := O.B1h i X hX φ
  refine ⟨hi,hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  simp only [Fld.G, ← Real.exp_sum]
  exact Real.exp_le_exp.mpr (sum_le_sum fun z _ => by linarith [O.fldO.Q_nonneg z φ])

theorem Q0 (x : Blk) : O.fldO.Q x 0 = 0 := by
  simp [fldO,fld,qI]

theorem direction_scale (x : Blk) (φ : Sm) :
    O.fldO.p x φ ≤ (P.L:ℝ)^(-(7/10):ℝ) * O.fldO.p (up (L := P.L) x) φ := by
  have hl := zero_lt_one.trans P.L1
  change pn O.S.par P.L x φ ≤ _ * pn O.S.par P.L (up (L := P.L) x) φ
  rw [pn_apply,pn_apply,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hpos O.S.par).le)
  apply C2_le _ (mul_nonneg (Real.rpow_nonneg hl.le _) (apply_nonneg _ _))
  intro α ha y hy
  have hz := shrink_cube P.odd x (show (P.L:ℝ)⁻¹ • y ∈ (P.L:ℝ)⁻¹ • cube x.pos from ⟨y,hy,rfl⟩)
  have h := le_C2 (lv O.S.par P.L (x.lev+1) φ) ha hz
  rw [lv_succ _ _ P.odd.pos, pa_scl, scl_apply, smul_inv_smul₀ hl.ne', abs_mul] at h
  have hd : 7/10 ≤ O.S.par.dφ := by
    change 7/10 ≤ scalingDimension e
    unfold scalingDimension
    linarith [O.S.sm.range.2]
  rw [Real.rpow_neg hl.le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hl _)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (h.trans (by rw [← lv_succ _ _ P.odd.pos]; exact le_rfl))
  exact (Real.rpow_le_rpow_of_exponent_le P.L1.le hd).trans
    ((le_mul_of_one_le_right (Real.rpow_nonneg hl.le _) (one_le_pow₀ P.L1.le)).trans (le_abs_self _))

end Orbit
end
end ConformalPhi4.BMS
