import ConformalPhi4.BMS.TaylorJet
import ConformalPhi4.BMS.Pointwise
import ConformalPhi4.BMS.Regulator
import ConformalPhi4.BMSTraceBound

/-! 附录 A，Taylor 估计的两个逐场版本。将指数写成能量 E，
在径向线段上用 t²E ≤ tE；供各阶积分的常数只依赖线性点值界。 -/

open MeasureTheory Finset
open scoped ENNReal InnerProductSpace
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling PointwiseEstimates GaussianSquare
noncomputable section
set_option maxHeartbeats 900000
variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

theorem trace_bound_uniform (hs : 4 ≤ σ) : TraceBound σ hσ X := by
  obtain ⟨A,hA,h⟩ := pointwise_fluctuation_bound 1 σ hs
  refine traceBound_of_B2 (κ := 1) (α := 1) zero_le_one zero_le_one hA.le fun ζ => ?_
  simpa using h (κ := 1) (α := 1) one_pos le_rfl ζ 1 le_rfl

theorem grad_scale (φ : Field σ hσ X) (t : ℝ) :
    gradientEnergy (t • φ) = t^2 * gradientEnergy φ := by
  unfold gradientEnergy
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  split
  · simp
  · change ‖t • (φ.val.ofLp x).ofLp i‖^2 = _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem regulatorOn_le_large {κ : ℝ} (hk : 0 ≤ κ) (Y : Set E3) (φ : Field σ hσ X) :
    regulatorOn κ Y φ ≤ largeReg κ φ := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hk
  refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
  split
  · exact le_rfl
  · let f : BlockL2 x.val := (φ.val.ofLp x).ofLp u
    have hi : IntegrableOn (fun y => f y ^ 2) (cb x.val) := (Lp.memLp f).integrable_sq
    have he : ‖f‖^2 = ∫ y in cb x.val, f y ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    exact (setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
      (Set.inter_subset_right (s := Y)).eventuallyLE).trans_eq he.symm

namespace Order
variable {n : ℕ}

private lemma scaled_high (K : Activity n σ hσ X) (φ : Field σ hσ X)
    (h H E : ℝ) {g : Field σ hσ X → ℝ} (hg : ∀ ψ, 0 < g ψ)
    {t : ℝ} (ht : g (t • φ) ≤ Real.exp (t*E)) :
    ENNReal.ofReal ((h / H)^n) * fieldJet n H K (t • φ) ≤
      ENNReal.ofReal (Real.exp (t*E)) *
        (zeroFieldNorm n h K + ENNReal.ofReal ((h / H)^n) *
          ⨆ ψ, fieldJet n H K ψ / ENNReal.ofReal (g ψ)) := by
  let N := ⨆ ψ, fieldJet n H K ψ / ENNReal.ofReal (g ψ)
  have hj : fieldJet n H K (t • φ) ≤ N * ENNReal.ofReal (g (t • φ)) :=
    (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hg _)).ne' ENNReal.ofReal_ne_top).mp
      (le_iSup (fun ψ => fieldJet n H K ψ / ENNReal.ofReal (g ψ)) (t • φ))
  refine le_trans (mul_le_mul_of_nonneg_left hj zero_le) ?_
  rw [← mul_assoc,mul_comm]
  exact mul_le_mul (ENNReal.ofReal_le_ofReal ht) (le_add_self) zero_le zero_le

private lemma scaled_reg {κ E : ℝ} (φ : Field σ hσ X) (hk : 0 < κ)
    (he : κ * gradientEnergy φ ≤ E) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    largeReg κ (t • φ) ≤ Real.exp (t*E) := by
  rw [largeReg,grad_scale,Real.exp_le_exp]
  have ht' : t^2 ≤ t := by nlinarith [ht.1,ht.2]
  linarith only [mul_le_mul_of_nonneg_left he ht.1,
    mul_le_mul_of_nonneg_right ht' (mul_nonneg hk.le (grad_nonneg φ))]

theorem taylor_field_uniform (n σ : ℕ) (hs : 4 ≤ σ) (κ γ cmin : ℝ)
    (hk : 0 < κ) (hg : 0 < γ) (hc : 0 < cmin) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L i : ℕ}, 0 < L → ∀ {Z : Finset Blk}, IsPoly L i Z → Z.card ≤ 8 →
    ∀ (Y : Set E3), MeasurableSet Y → Y ⊆ blockRegion Z →
      (1/2 : ℝ≥0∞) ≤ volume (blockRegion Z \ Y) →
    ∀ {d c : ℝ}, 0 < d → d ≤ 1 → cmin ≤ c →
    ∀ (K : Activity n σ ((by decide : 2 ≤ 4).trans hs) Z) (H : ℝ), activityRadius c d ≤ H →
    ∀ φ,
      let h := activityRadius c d
      let size := zeroFieldNorm n h K + ENNReal.ofReal ((h/H)^n) *
        ⨆ ψ, fieldJet n H K ψ / ENNReal.ofReal (regulatorOn κ Y ψ)
      size ≠ ⊤ →
      fieldJet n h K φ ≤ ENNReal.ofReal
        (A * Real.exp (γ*d*quarticOn (blockRegion Z \ Y) φ) * largeReg κ φ) * size := by
  obtain ⟨C,hC,h⟩ := cube_sobolev σ hs
  let B := coefficient C κ γ
  have hB : 0 < B := by unfold B coefficient; positivity
  obtain ⟨A,hA,hj⟩ := taylor_jet n (B/cmin) (by positivity)
  refine ⟨A,hA,?_⟩
  intro L i hL Z hp h8 Y hY _ hv d c hd hd' hc' K H hH φ r S hS
  let Q := quarticOn (blockRegion Z \ Y) φ
  let E := γ*d*Q + κ*gradientEnergy φ
  have hQ : 0 ≤ Q := quartic_nn _ _
  have hG := grad_nonneg φ
  have he : κ*gradientEnergy φ ≤ E := le_add_of_nonneg_left (by positivity)
  have hE := (mul_nonneg hk.le hG).trans he
  have hcp := hc.trans_le hc'
  have hr : 0 < r := by unfold r activityRadius; positivity
  have hreg : A * Real.exp (γ*d*Q) * largeReg κ φ = A * Real.exp E := by
    rw [largeReg,mul_assoc,← Real.exp_add]
  rw [hreg]
  refine hj K φ r H E S hr (hr.trans_le hH) hE hS ?_ le_self_add
    (fun t ht => scaled_high K φ r H E (g := regulatorOn κ Y) (fun _ => Real.exp_pos _)
      ((regulatorOn_le_large hk.le _ _).trans (scaled_reg φ hk he ht)))
  have hb : PositiveBound φ (1 + C * gradientEnergy φ) := by
    intro x a ha y hy
    have h₁ := h φ x a y hy
    rw [if_neg ha,zero_add] at h₁
    exact (linearize _).trans (add_le_add_right h₁ _)
  have hm : MeasurableSet (blockRegion Z) := Z.measurableSet_biUnion fun _ _ => cb_meas _
  have h₁ : d ^ (1/4 : ℝ) * directionNorm σ _ Z φ ≤ B * (1 + E) :=
    (scaled_field hL hp h8 (hm.diff hY) Set.sdiff_subset hv hd hd' (by positivity) hb).trans
      (field_linear hC hk hg hd hG hQ)
  have hv' : 0 < d ^ (1/4 : ℝ) := by positivity
  apply le_trans ((le_div_iff₀' hv').mpr h₁)
  unfold r activityRadius
  rw [Real.rpow_neg hd.le]
  calc
    _ = B/cmin * (cmin * (d ^ (1/4 : ℝ))⁻¹) * (1+E) := by field_simp
    _ ≤ _ := by gcongr

theorem taylor_fluctuation_pointwise (n σ : ℕ) (hs : 4 ≤ σ) {κ κ' : ℝ}
    (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L : ℕ} {ε : ℝ}, 1 ≤ L → 0 < ε →
      ∀ {X : Finset Blk} (K : Activity n σ ((by decide : 2 ≤ 4).trans hs) X)
      {h : ℝ}, 0 < h →
      let r := referenceRadius L ε
      let S := zeroFieldNorm n r K + ENNReal.ofReal ((r/h)^n) * fieldNorm n h κ K
      S ≠ ⊤ → ∀ ζ, fieldJet n r K ζ ≤
        ENNReal.ofReal (A * fluctReg κ (fluctuationStrength L ε κ') ζ) * S := by
  obtain ⟨C,hC,h⟩ := cube_sobolev σ hs
  have hp := hk'.1
  obtain ⟨A,hA,hj⟩ := taylor_jet n ((1+C) / κ'^(1/2:ℝ)) (by positivity)
  refine ⟨A,hA,?_⟩
  intro L ε hL he X K H hH r S hS ζ
  let α := fluctuationStrength L ε κ'
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hl' := zero_lt_one.trans_le hl
  have hr : 0 < r := Real.rpow_pos_of_pos hl' _
  have ha : 0 < α := by unfold α fluctuationStrength; positivity
  have hak : α ≤ κ := (mul_le_of_le_one_right hp.le
    (Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith : -(3+ε)/2 ≤ 0))).trans hk'.2
  let E := κ * gradientEnergy ζ + α * massEnergy ζ
  have hm := mass_nonneg ζ
  have hg := grad_nonneg ζ
  have hE : 0 ≤ E := by unfold E; positivity
  rw [fluctReg,largeReg,← Real.exp_add]
  refine hj K ζ r H E S hr hH hE hS ?_ le_self_add
    (fun t ht => scaled_high K ζ r H E (g := largeReg κ) (fun _ => Real.exp_pos _)
      (scaled_reg ζ hk (le_add_of_nonneg_right (mul_nonneg ha.le hm)) ht))
  have hq : α ^ (1/2:ℝ) * directionNorm σ _ X ζ ≤ (1+C) * (1+E) := by
    refine scaled_norm_le ζ (by positivity) (by positivity) fun x u y hy => ?_
    refine quadratic hC hg hm ha hak ((h ζ x u y hy).trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add_left (by split <;> simp [hm]) _) hC.le
  have hα : α ^ (1/2:ℝ) = κ' ^ (1/2:ℝ) * r⁻¹ := by
    unfold α fluctuationStrength r referenceRadius
    rw [Real.mul_rpow hp.le (by positivity),← Real.rpow_mul hl'.le,
      show -(3+ε)/2 * (1/2) = -((3+ε)/4) by ring,Real.rpow_neg hl'.le]
  rw [hα] at hq
  apply le_trans ((le_div_iff₀' (by positivity : 0 < κ' ^ (1/2:ℝ) * r⁻¹)).mpr hq)
  exact le_of_eq (by field_simp)

end Order
end
end ConformalPhi4.BMS
