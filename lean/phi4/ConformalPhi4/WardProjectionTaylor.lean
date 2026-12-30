import ConformalPhi4.WardProjectionJet
import ConformalPhi4.WardDisjointProduct
import ConformalPhi4.BMSInsertionRegion

/-! Mixed Taylor estimate on a small polymer with a tilde potential
on the complement. The ninth order term uses the enlarged radius. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
variable {K₁ K₀ Kv CL A κ' c G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (hh : 0 < activityRadius c gbar)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  (ho : Odd L) (hl : 32 ≤ L) (he : e ≤ 1/5)
  (hz : IsPoly L 1 Z) (hsmall : Z.card ≤ 8)
  (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)

lemma zero_reg (κ : ℝ) : largeReg κ (0 : Field σ hσ X) = 1 := by
  have ha (x : X) (a : {a // a ∈ mi σ}) :
      ((0 : Field σ hσ X).val.ofLp x).ofLp a = 0 := rfl
  simp only [largeReg,gradientEnergy,ha,norm_zero,zero_pow (by decide : 2 ≠ 0),
    ite_self,sum_const_zero,mul_zero,Real.exp_zero]

include ho hl he hk hz hx in
theorem scaled_reg (φ : Field σ hσ Z) :
    largeReg (2*κ) (shrinkField ho (scalingDimension e) hu φ) ≤
      regulatorOn κ (scaledRegion L X) φ := by
  refine le_trans ?_ (regulator_shrink_b0 ho hl he hσ hu hx.2 hz.2 κ hk φ)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))

include H hk hh hd ho hl he hz hsmall hx h8 hu in
theorem taylor_jet_of_low {f : Field σ hσ X → ℂ} (hf : Regular f)
    {r : ℝ} (hn : ((L:ℝ)^(-scalingDimension e))^9 ≤ r)
    {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (hv : zeroFieldNorm (activityRadius c gbar)
      (fun ψ => f (shrinkField ho (scalingDimension e) hu ψ)) ≤ ENNReal.ofReal r * b)
    (hF : ∀ ψ, fieldJet (activityRadius c gbar) f ψ ≤ b * ENNReal.ofReal (largeReg (2*κ) ψ))
    (φ : Field σ hσ Z) :
    let h := activityRadius c gbar
    let s := (L:ℝ)^(-scalingDimension e)
    let Q := quarticOn (blockRegion Z \ scaledRegion L X) φ
    fieldJet h (fun ψ => f (shrinkField ho (scalingDimension e) hu ψ)) φ ≤
      ENNReal.ofReal (G * Real.exp (1/8*gbar*Q) * largeReg κ φ) *
        (2 * ENNReal.ofReal r * b) := by
  intro h s Q
  let Y := scaledRegion L X
  have hm := scaled_meas ho.pos X
  have hy : Y ⊆ blockRegion Z := by
    rw [← scaled_kids ho (i := 0) hz.2]
    exact Set.iUnion₂_mono' fun x hx => ⟨x,(mem_kids ho (i := 0) hz.2).mpr (hu _ hx),Set.Subset.refl _⟩
  have hvol := scaled_volume_ge ((by decide : 4 ≤ 32).trans hl) hz.1.1 h8
  have hs : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast ho.pos) _
  have hs' : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ho.pos) (neg_nonpos.mpr hd)
  obtain ⟨J,hJ⟩ := hf.shrink ho hu (scalingDimension e) hd
  have low : zeroFieldNorm h J ≤ ENNReal.ofReal r * b := by
    rw [hJ]
    exact hv
  have high : (⨆ ψ, fieldJet (h/s) J ψ / ENNReal.ofReal (regulatorOn κ Y ψ)) ≤ b := by
    refine iSup_le fun ψ => (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr
      (show 0 < regulatorOn κ Y ψ from Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mpr ?_
    rw [hJ]
    exact (shrink_high ho hu hf hh.le ψ).trans ((hF _).trans (mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (scaled_reg hk ho hl he hz hx hu ψ)) zero_le))
  have hq : h/(h/s) = s := by
    have : 0 < h := hh
    field_simp
  have hcost : zeroFieldNorm h J + ENNReal.ofReal ((h/(h/s))^9) *
      (⨆ ψ, fieldJet (h/s) J ψ / ENNReal.ofReal (regulatorOn κ Y ψ)) ≤
        2 * ENNReal.ofReal r * b := by
    rw [hq,two_mul,add_mul]
    exact add_le_add low (mul_le_mul (ENNReal.ofReal_le_ofReal
      hn) high zero_le zero_le)
  have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hb) hcost
  rw [← hJ]
  exact (H.taylorField Z 1 hz hsmall Y hm hy hvol J (h/s)
    ((le_div_iff₀ hs).mpr (mul_le_of_le_one_right hh.le hs')) φ hfin).trans
      (mul_le_mul_of_nonneg_left hcost zero_le)

include H hk hh hd ho hl he hz hsmall hx h8 hu in
theorem taylor_jet {f : Field σ hσ X → ℂ} (hf : Regular f)
    {n : ℕ} (hn : n ≤ 9) (hv : Vanish f n) {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (hF : ∀ ψ, fieldJet (activityRadius c gbar) f ψ ≤ b * ENNReal.ofReal (largeReg (2*κ) ψ))
    (φ : Field σ hσ Z) :
    let h := activityRadius c gbar
    let s := (L:ℝ)^(-scalingDimension e)
    let Q := quarticOn (blockRegion Z \ scaledRegion L X) φ
    fieldJet h (fun ψ => f (shrinkField ho (scalingDimension e) hu ψ)) φ ≤
      ENNReal.ofReal (G * Real.exp (1/8*gbar*Q) * largeReg κ φ) *
        (2 * ENNReal.ofReal (s^n) * b) := by
  intro h s Q
  have hs := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ho.pos : (1:ℝ) ≤ L)
    (neg_nonpos.mpr hd)
  refine taylor_jet_of_low H hk hh hd ho hl he hz hsmall hx h8 hu hf
    (pow_le_pow_of_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _) hs hn) hb ?_ hF φ
  refine (shrink_low ho hu hf hh.le hd hv).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  exact (hF 0).trans_eq (by rw [zero_reg,ENNReal.ofReal_one,mul_one])

lemma absorption {q : ℝ} (hG : 0 ≤ G) (hg : 0 < gbar) (hq : 0 ≤ q)
    (n : ℕ) (φ : Field σ hσ Z) :
    ENNReal.ofReal (G * Real.exp (1/8*gbar*q) * largeReg κ φ) *
      ENNReal.ofReal (2^n * Real.exp (-(gbar/4)*q)) ≤
    ENNReal.ofReal G * 2^n * ENNReal.ofReal (largeReg κ φ) := by
  have hp : 0 ≤ largeReg κ φ := (Real.exp_pos _).le
  have ht : Real.exp (1/8*gbar*q) * Real.exp (-(gbar/4)*q) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]; nlinarith
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal (show G * Real.exp (1/8*gbar*q) * largeReg κ φ *
      (2^n * Real.exp (-(gbar/4)*q)) ≤ G * 2^n * largeReg κ φ from ?_)).trans_eq ?_
  · calc
      _ = G*2^n*largeReg κ φ * (Real.exp (1/8*gbar*q)*Real.exp (-(gbar/4)*q)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hG,
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

include H hk hh hg hd ho hl he hz hsmall hx h8 hu in
theorem taylor_field_of_low {f : Field σ hσ X → ℂ} (hf : Regular f)
    {r : ℝ} (hn : ((L:ℝ)^(-scalingDimension e))^9 ≤ r)
    {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (hv : zeroFieldNorm (activityRadius c gbar)
      (fun ψ => f (shrinkField ho (scalingDimension e) hu ψ)) ≤ ENNReal.ofReal r * b)
    (hF : ∀ ψ, fieldJet (activityRadius c gbar) f ψ ≤ b * ENNReal.ofReal (largeReg (2*κ) ψ))
    (hG : 0 ≤ G) {V : Field σ hσ Z → ℂ}
    (hr : Regular (fun ψ => Complex.exp (-V ψ)))
    (hV : StablePotential (activityRadius c gbar) (referenceRadius L e) gbar
      (blockRegion Z \ scaledRegion L X) V) :
    let s := (L:ℝ)^(-scalingDimension e)
    fieldNorm (activityRadius c gbar) κ (fun ψ =>
      f (shrinkField ho (scalingDimension e) hu ψ) * Complex.exp (-V ψ)) ≤
        ENNReal.ofReal G * 2^Z.card * (2 * ENNReal.ofReal r * b) := by
  intro s
  apply fieldNorm_le_of_jet
  intro φ
  have hq : 0 ≤ quarticOn (blockRegion Z \ scaledRegion L X) φ :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have h₁ := taylor_jet_of_low H hk hh hd ho hl he hz hsmall hx h8 hu hf hn hb hv hF φ
  refine (fieldJet_mul_le (hf.shrink ho hu _ hd) hr hh.le φ).trans
    ((mul_le_mul h₁ (stableJet hV φ) zero_le zero_le).trans ?_)
  rw [mul_right_comm,mul_right_comm (ENNReal.ofReal G * 2^Z.card)]
  exact mul_le_mul_of_nonneg_right (absorption hG hg hq _ φ) zero_le

include H hk hh hg hd ho hl he hz hsmall hx h8 hu in
theorem taylor_field {f : Field σ hσ X → ℂ} (hf : Regular f)
    {n : ℕ} (hn : n ≤ 9) (hv : Vanish f n) {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (hF : ∀ ψ, fieldJet (activityRadius c gbar) f ψ ≤ b * ENNReal.ofReal (largeReg (2*κ) ψ))
    (hG : 0 ≤ G) {V : Field σ hσ Z → ℂ}
    (hr : Regular (fun ψ => Complex.exp (-V ψ)))
    (hV : StablePotential (activityRadius c gbar) (referenceRadius L e) gbar
      (blockRegion Z \ scaledRegion L X) V) :
    let s := (L:ℝ)^(-scalingDimension e)
    fieldNorm (activityRadius c gbar) κ (fun ψ =>
      f (shrinkField ho (scalingDimension e) hu ψ) * Complex.exp (-V ψ)) ≤
        ENNReal.ofReal G * 2^Z.card * (2 * ENNReal.ofReal (s^n) * b) := by
  intro s
  have hs := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ho.pos : (1:ℝ) ≤ L)
    (neg_nonpos.mpr hd)
  refine taylor_field_of_low H hk hh hg hd ho hl he hz hsmall hx h8 hu hf
    (pow_le_pow_of_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _) hs hn) hb ?_ hF hG hr hV
  refine (shrink_low ho hu hf hh.le hd hv).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  exact (hF 0).trans_eq (by rw [zero_reg,ENNReal.ofReal_one,mul_one])

end
end ConformalPhi4.BMS.Projection
