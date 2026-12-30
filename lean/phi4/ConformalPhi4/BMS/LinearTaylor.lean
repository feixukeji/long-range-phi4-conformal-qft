import ConformalPhi4.BMS.LinearFine

/-! 对重标度后的余项应用逐方向 Taylor 估计。先把场按总能量缩小，
再用 B2(ii) 的一阶界；最高阶余项只用通常的 Fréchet 光滑性。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Linear
open Flow Flow.FC Tiling Classical
open private Order.line_bound Order.eval_le_jet Order.eval_le_scaled_top Order.jet_of_eval
  from ConformalPhi4.BMS.TaylorJet
open private Order.scaled_reg from ConformalPhi4.BMS.TaylorField
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}
  {K₁ K Kᵥ Cₗ A κ κ' c cmin G ε d p η δ h t r : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}
local notation "H₀" => activityRadius c d
local notation "T₀" => referenceRadius L ε
local notation "Δ" => scalingDimension ε

def factor (n : ℕ) (C : ℝ) := ((n+1:ℕ):ℝ) * (1+(n:ℝ)*C)^n * Real.exp 1
lemma factor_pos (n : ℕ) {C : ℝ} (hC : 0 < C) : 0 < factor n C := by unfold factor; positivity

private lemma taylor {f : Field σ hσ Z → ℂ} (hf : ContDiff ℝ n f) (φ : Field σ hσ Z)
    {h H E C : ℝ} {S : ℝ≥0∞} (hh : 0 < h) (hH : 0 < H) (hC : 0 < C)
    (hE : 0 ≤ E) (hS : S ≠ ⊤)
    (hφ : directionNorm σ hσ Z φ ≤ C*h*(1+E))
    (h₀ : zeroFieldNorm n h f ≤ S)
    (hₙ : ∀ t ∈ Set.Icc (0:ℝ) 1, ENNReal.ofReal ((h/H)^n) * fieldJet n H f (t • φ) ≤
      ENNReal.ofReal (Real.exp (t*E)) * S) :
    fieldJet n h f φ ≤ ENNReal.ofReal (factor n C * Real.exp E) * S := by
  let B := 1 + (n:ℝ)*C
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hBC : (n:ℝ)*C ≤ B := le_add_of_nonneg_left zero_le_one
  have hBp := zero_lt_one.trans_le hB
  have hs := ENNReal.toReal_nonneg (a := S)
  have hb := Order.line_bound hf hh hC hE hs hφ hB hBC
    (fun j hj v hv => (ENNReal.ofReal_le_iff_le_toReal hS).mp
      ((Order.eval_le_jet f 0 hh hj v hv).trans h₀))
    (fun t ht v hv => by
      have hu := (Order.eval_le_scaled_top f (t • φ) hh hH v hv).trans (hₙ t ht)
      have he := (ENNReal.ofReal_le_iff_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)).mp hu
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at he
      exact he.trans_eq (mul_comm _ _))
  refine le_trans (Order.jet_of_eval (n := n) f φ hh (a := B^n * S.toReal * Real.exp (1+E)) ?_) ?_
  · intro j hj v hv
    have he := hb j hj 1 (Set.right_mem_Icc.mpr zero_le_one) v hv
    rw [one_smul,one_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hB (Nat.sub_le n j)) hs) (Real.exp_pos _).le)
  · have := factor_pos n hC
    conv_rhs => rw [← ENNReal.ofReal_toReal hS,← ENNReal.ofReal_mul (by positivity)]
    rw [Real.exp_add]
    exact le_of_eq (congrArg ENNReal.ofReal (by unfold factor B; ring))

lemma high (ho : Odd L) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    {f : Field σ hσ X → ℂ} (hf : ContDiff ℝ n f) (hh : 0 < h)
    (φ : Field σ hσ Z) :
    fieldJet n (h/((L:ℝ)^(-Δ))) (fun ψ => f (shrinkField ho Δ hu ψ)) φ ≤
      fieldJet n h f (shrinkField ho Δ hu φ) := by
  let T : Field σ hσ Z →L[ℝ] Field σ hσ X := ⟨_,continuous_shrinkField ho hu Δ⟩
  let s := (L:ℝ)^(-Δ)
  have hs : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast ho.pos) _
  have hc (v) (hv : directionNorm σ hσ Z v ≤ 1) : directionNorm σ hσ X (T v) ≤ s :=
    (direction_shrinkField ho hu Δ v).trans (mul_le_of_le_one_right hs.le hv)
  change fieldJet n (h/s) (f ∘ T) φ ≤ _
  conv_rhs => rw [← div_mul_cancel₀ h hs.ne']
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [T.iteratedFDeriv_comp_right hf φ (by exact_mod_cast hj'),mul_pow,mul_div_right_comm,
    ENNReal.ofReal_mul (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left (iSup_le fun v => ?_) zero_le
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have he := Projection.sharp_scale (directionNorm σ hσ X)
    (iteratedFDeriv ℝ j f (T φ)) (r := fun _ => s) (fun _ => hs)
    (fun i => T (v i).val) (fun i => hc _ (v i).property)
  simpa only [prod_const,card_univ,Fintype.card_fin] using! he

def control (cmin G : ℝ) := G * Real.exp 1 / cmin

namespace Setup
variable (B : Setup n K₁ K Kᵥ Cₗ A κ κ' c cmin G σ L hσ ε d p η δ D M u)
include B

private lemma direction (ho : Odd L) (hz : IsPoly L 1 Z) (hZ : Z.card ≤ 8)
    (h8 : X.card ≤ 8) (hu : ∀ x ∈ X, up (L := L) x ∈ Z) (φ : Field σ hσ Z) :
    let E := 1/8*d*quarticOn (blockRegion Z \ scaledRegion L X) φ + κ*gradientEnergy φ
    directionNorm σ hσ Z φ ≤ control cmin G * H₀ * (1 + E) := by
  intro E
  have hY : scaledRegion L X ⊆ blockRegion Z := by
    rw [← scaled_kids ho (i := 0) hz.2]
    exact Set.iUnion₂_mono' fun x hx => ⟨x,(mem_kids ho (i := 0) hz.2).mpr (hu _ hx),Set.Subset.refl _⟩
  have hvol := scaled_volume_ge (by have := B.hl; omega : 4 ≤ L) hz.1.1 h8
  let Y := blockRegion Z \ scaledRegion L X
  have hQ : 0 ≤ quarticOn Y φ := sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hd := B.hd.1
  have hk := B.hk
  have hG := B.hG
  have hc := B.hc
  have hgrad := GaussianSquare.grad_nonneg φ
  have hE : 0 ≤ E := add_nonneg (mul_nonneg (by positivity) hQ) (by positivity)
  let t := (1+E)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right hE)
  have hs := B.localEst.pointwiseField Z 1 hz hZ _ (scaled_meas ho.pos X) hY hvol
    (t • φ) 1 (by have := B.hn; omega)
  have hem : 1/8*d*quarticOn Y (t • φ) + κ*gradientEnergy (t • φ) ≤ 1 := by
    rw [quarticOn_smul,grad_scale]
    have he : t * E ≤ 1 := by
      unfold t; rw [inv_mul_le_iff₀ (by positivity)]; linarith
    change t*(1/8*d*quarticOn Y φ + κ*gradientEnergy φ) ≤ 1 at he
    linarith only [he,mul_le_mul_of_nonneg_right
      (pow_le_of_le_one ht.le ht' (by decide : 4 ≠ 0)) (show 0 ≤ 1/8*d*quarticOn Y φ by positivity),
      mul_le_mul_of_nonneg_right (pow_le_of_le_one ht.le ht' (by decide : 2 ≠ 0))
        (mul_nonneg hk.le hgrad)]
  rw [pow_one,map_smul_eq_mul,Real.norm_of_nonneg ht.le,Nat.cast_one,
    largeReg,mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add] at hs
  have hte := hs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hem) (by positivity))
  have hc' : cmin ≤ c := B.hcc
  unfold t at hte
  rw [inv_mul_le_iff₀ (by positivity)] at hte
  refine hte.trans ?_
  rw [activityRadius,control,show -(1:ℝ)/4 = -(1/4:ℝ) by ring]
  have hpos : 0 ≤ (G * Real.exp 1 / cmin) * (d ^ (-(1/4):ℝ)) * (1+E) := by positivity
  exact (show (1+E)*(G*d^(-(1/4):ℝ)*Real.exp 1) =
      (G * Real.exp 1 / cmin) * (d ^ (-(1/4):ℝ)) * (1+E) * cmin by field_simp).trans_le
    ((mul_le_mul_of_nonneg_left hc' hpos).trans_eq (by ring))

lemma taylor_bound (ho : Odd L) (hz : IsPoly L 1 Z) (hZ : Z.card ≤ 8)
    (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    {f : Field σ hσ X → ℂ} (hf : ContDiff ℝ n f) (he : ∀ x, f (-x) = f x)
    (hflat : Projection.flat (bar X) f) {U : ℝ≥0∞} (hU : U ≠ ⊤)
    (hj : ∀ ψ, fieldJet n H₀ f ψ ≤ U * ENNReal.ofReal (largeReg (2*κ) ψ)) (φ : Field σ hσ Z) :
    fieldJet n H₀ (fun ψ => f (shrinkField ho Δ hu ψ)) φ ≤
      ENNReal.ofReal (factor n (control cmin G) *
        Real.exp (1/8*d*quarticOn (blockRegion Z \ scaledRegion L X) φ) * largeReg κ φ) *
        (ENNReal.ofReal (delta L Δ) * U) := by
  let s := (L:ℝ)^(-Δ)
  have hs : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast ho.pos) _
  have hh := zero_lt_one.trans_le B.hh
  have hd : 7/10 ≤ Δ := by unfold scalingDimension; linarith [B.he.2]
  have hs' : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ho.pos) (by linarith)
  let E := 1/8*d*quarticOn (blockRegion Z \ scaledRegion L X) φ + κ*gradientEnergy φ
  have hk := B.hk
  have hd' := B.hd.1
  have hgrad := GaussianSquare.grad_nonneg φ
  have hq : 0 ≤ quarticOn (blockRegion Z \ scaledRegion L X) φ :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hE : κ*gradientEnergy φ ≤ E := le_add_of_nonneg_left (by positivity)
  have hG := B.hG
  have hc := B.hc
  have hC : 0 < control cmin G := by unfold control; positivity
  let T : Field σ hσ Z →L[ℝ] Field σ hσ X := ⟨_,continuous_shrinkField ho hu Δ⟩
  have h₀ := (origin B.hn ho B.hl hx h8 hu hd hf he hflat H₀).trans
    (mul_le_mul_of_nonneg_left ((hj 0).trans_eq
      (by rw [Projection.zero_reg,ENNReal.ofReal_one,mul_one])) zero_le)
  rw [largeReg,mul_assoc (factor ..),← Real.exp_add]
  refine taylor (hf.comp T.contDiff) φ hh (div_pos hh hs) hC
    ((mul_nonneg hk.le hgrad).trans hE) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU)
    (B.direction ho hz hZ h8 hu φ) h₀ ?_
  intro t ht
  have hscale : (H₀/(H₀/s))^n ≤ delta L Δ := by
    rw [show H₀/(H₀/s) = s by field_simp]
    exact (pow_le_pow_of_le_one hs.le hs' (by have := B.hn; omega : 6 ≤ n)).trans (sixth ho hd)
  have hh' := (high ho hu hf hh (t • φ)).trans ((hj _).trans
    (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      ((Projection.scaled_reg hk.le ho (by have := B.hl; omega) B.he.2 hz hx hu _).trans
        ((regulatorOn_le_large hk.le _ _).trans (Order.scaled_reg φ hk hE ht)))) zero_le))
  exact (mul_le_mul (ENNReal.ofReal_le_ofReal hscale) hh' zero_le zero_le).trans_eq
    (by rw [← mul_assoc,mul_comm])

end Setup
end
end ConformalPhi4.BMS.Order.Linear
