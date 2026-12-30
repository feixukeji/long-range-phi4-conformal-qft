import ConformalPhi4.WardShiftEstimate
import ConformalPhi4.WardParity

/-! The full marked map between unequal regulator spaces. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 900000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics

variable {K₂ C E : ℝ}

structure ShiftMap (A : D.Dynamics P ε) (g m K₂ C E : ℝ) (n : ℕ) (y : Blk) where
  free : A.W (2*P.κ) y →ₗ[ℝ] A.V (parentMark P.L y)
  main : Principal A g m (2*P.κ) K₂ n y
  formula : ∀ v, (free v).val = relabelRemainder P.L 0 1 (oneMark A g m n 0 v.val)
  parity : ∀ v, free (Anchored.even v) = Anchored.even (free v)
  bound : ∀ v, Anchored.size (free v) ≤ fieldPrice C * Anchored.size v
  err_h : ∀ v, Anchored.size (free v - main.map v) ≤ C * ε^(1/4:ℝ) * Anchored.size v
  err_star : ∀ v, Anchored.starNorm (free v - main.map v) ≤ E * ε *
    (Anchored.starNorm v + P.starCost * ε^(9/4:ℝ) * Anchored.size v)

set_option maxHeartbeats 2000000 in
theorem ShiftReady.operator (R : ShiftReady D P K₂ C E ε) (H : A.Critical g m) (n : ℕ) (y : Blk) :
    Nonempty (ShiftMap A g m K₂ C E n y) := by
  obtain ⟨hl,h₂,hC,hE,he,hf,hs,hL⟩ := R
  obtain ⟨CL,G,hG⟩ := hL A
  have hk : P.κ ≤ 2*P.κ := by linarith [P.κp]
  have ha := P.κp.le.trans hk
  have hε := A.S.small.range.1
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  obtain ⟨U⟩ := H.principal_operator he hG hk le_rfl hl h₂ n y
  choose Q hQ hT using (H.line_at he hG hk n (y := y))
  let T (v : A.W (2*P.κ) y) := (hT v).some
  have ht (v : A.W (2*P.κ) y) := (T v).bare_regular hG ha A.alpha_nonneg A.radius_pos hd
    (rep_fin v) (rep_off v)
  have hmix (v : A.W (2*P.κ) y) :
      0 ≤ Anchored.starNorm v + P.starCost * ε^(9/4:ℝ) * Anchored.size v := by
    have := P.cp
    have := N.hi_pos
    exact add_nonneg (apply_nonneg Anchored.starNorm v)
      (mul_nonneg (by unfold Plan.starCost; positivity) (apply_nonneg Anchored.size v))
  have herr (v : A.W (2*P.κ) y) :
      ∃ r : A.V (parentMark P.L y), r.val =
        relabelRemainder P.L 0 1 ((T v).marked - (T v).bare) ∧
      Anchored.size r ≤ C * ε^(1/4:ℝ) * Anchored.size v ∧ Anchored.starNorm r ≤ E * ε *
        (Anchored.starNorm v + P.starCost * ε^(9/4:ℝ) * Anchored.size v) := by
    have hx := (rep_norm v).trans_ne ENNReal.ofReal_ne_top
    have hz := (rep_jet v).trans_ne ENNReal.ofReal_ne_top
    have hb := hf A g m H n y _ _ (T v) (hQ v) (rep_poly v) (rep_off v) hx 10 le_rfl
    have hb' := hs A g m H n y _ _ (T v) (hQ v) (rep_poly v) (rep_off v) hx hz 10 le_rfl
    have hc : 0 ≤ P.starCost * ε^(9/4:ℝ) := by
      have := P.cp
      have := N.hi_pos
      unfold Plan.starCost; positivity
    have hv := apply_nonneg Anchored.size v
    rw [rep_norm v,← ENNReal.ofReal_mul (by positivity)] at hb
    unfold starSize at hb'
    rw [rep_norm v,rep_jet v,← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_add (apply_nonneg Anchored.starNorm v) (mul_nonneg hc hv),
      ← ENNReal.ofReal_mul (by positivity)] at hb'
    obtain ⟨r,hr,hr₁,hr₂⟩ := Anchored.transfer P.odd.pos ((T v).marked-(T v).bare)
      (fun X hx => ((T v).regular_marked X).sub (ht v X hx))
      (fun X hx hy φ => sub_eq_zero.mpr (((T v).off X hy φ).trans
        ((T v).bare_off (rep_off v) X hx hy φ).symm)) (by norm_num : (0:ℝ) ≤ 10)
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hb hb'
    exact ⟨r,hr,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hv)).mp hr₁,
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (hmix v))).mp hr₂⟩
  choose r hr h₁ h₂' using herr
  let F (v : A.W (2*P.κ) y) := U.map v + r v
  have hF (v : A.W (2*P.κ) y) :
      (F v).val = relabelRemainder P.L 0 1 (T v).marked := by
    change (U.map v).val + (r v).val = _
    rw [U.formula,← formula_relabel (T v),hr]
    funext X φ
    simp only [relabelRemainder,Pi.add_apply,Pi.sub_apply]
    split <;> simp
  have hlin (v w : A.W (2*P.κ) y) (a b : ℝ) : F (a • v + b • w) = a • F v + b • F w := by
    let u := a • v + b • w
    have hc (X) (φ) : rep u X φ = (a:ℂ)*rep v X φ + (b:ℂ)*rep w X φ := by
      rw [congrFun (rep_val u) X,congrFun (rep_val v) X,congrFun (rep_val w) X]
      simp only [u,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
        Complex.real_smul]
    have hq (x : A.W (2*P.κ) y) (X) (φ) : Q x X φ = Q u X φ :=
      congrFun (congrFun ((hQ x).trans (hQ u).symm) X) φ
    have hq' : ∀ X, fieldNorm A.S.rg.h (2*P.κ) (Q u X) ≠ ⊤ := by
      apply supported_finite P.odd.pos
      · rw [hQ]; exact stepInputK_supported _ (H.adm n).support
      · rw [hQ]; exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
          ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) ((field_mono (A := A) hk).trans
            (H.input_bounds he n).1)
    have hu := (T u).marked_linear (T v) (T w) hG ha A.alpha_nonneg A.S.pos (H.couplings he n)
      A.radius_pos (hq v) (hq w) hq' (rep_fin v) (rep_fin w) (rep_off v) (rep_off w) hc
    apply Subtype.ext
    change (F u).val = a • (F v).val + b • (F w).val
    rw [hF u,hF v,hF w]
    funext X φ
    simp only [relabelRemainder,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
    split_ifs
    · exact hu _ _
    · simp
  let f : A.W (2*P.κ) y →ₗ[ℝ] A.V (parentMark P.L y) :=
    { toFun := F
      map_add' := fun v w => by simpa using hlin v w 1 1
      map_smul' := fun a v => by simpa using hlin v v a 0 }
  have heq (v) : f v - U.map v = r v := add_sub_cancel_left _ _
  refine ⟨⟨f,U,?_,?_,?_,fun v => by rw [heq]; exact h₁ v,fun v => by rw [heq]; exact h₂' v⟩⟩
  · intro v
    have hv : values (rep v) = v.val := rep_val v
    rw [← hv,oneMark_zero H (T v) (hQ v) (rep_poly v)]
    exact hF v
  · intro v
    have hK (X) (φ) : Q v X (-φ) = Q (Anchored.flip v) X φ :=
      (congrFun (congrFun (hQ v) X) (-φ)).trans ((stepInputK_neg (H.adm n).support
        (H.adm n).symmetry (A.J.D.C : E3 → ℝ) X φ).trans
          (congrFun (congrFun (hQ (Anchored.flip v)) X) φ).symm)
    have hv (X) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) : rep (A := A) v X (-φ) = (1:ℂ)*rep (A := A) (Anchored.flip v) X φ :=
      (congrFun (congrFun (rep_val (A := A) v) X) (-φ)).trans
        ((congrFun (congrFun (rep_val (A := A) (Anchored.flip v)) X) φ).symm.trans (one_mul _).symm)
    have hf' : f (Anchored.flip v) = Anchored.flip (f v) := by
      apply Subtype.ext
      refine (hF _).trans (Eq.trans ?_ (congrArg Anchored.flipData (hF v).symm))
      exact (Anchored.flip_relabel (f := (T v).marked) (g := (T (Anchored.flip v)).marked)
        (i := 1) (fun X _ φ => ((T v).marked_flip _ hK hv X φ).trans (one_mul _)) P.odd.pos).symm
    simp only [Anchored.even_apply,map_smul,map_add,hf']
  · intro v
    have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
    refine (map_add_le_add Anchored.size (U.map v) (r v)).trans
      ((add_le_add (U.main_h v) (h₁ v)).trans ?_)
    rw [fieldPrice,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC.le (Real.rpow_le_one hε.le hε' (by norm_num)))
        (apply_nonneg Anchored.size v))

end
end ConformalPhi4.Volume
