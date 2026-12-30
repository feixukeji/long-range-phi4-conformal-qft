import ConformalQFT.RadialGapMoments

/-! Integrating the tilted kernel against the inner tests. The domination
in this file is only at fixed ultraviolet and infrared cutoffs. -/
namespace ConformalQFT.Radial
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Classical
open Abstract (scale)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r : ℕ}
    {f : ConformalQFT.Test} {x : Fin r → R3}

def weight (u : Fin r → ConformalQFT.Test) (x : Fin r → R3) := ∏ i, u i (x i)

lemma weight_int (u : Fin r → ConformalQFT.Test) : Integrable (weight u) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := fun i => ⇑(u i)) fun i => (u i).integrable

lemma weight_meas (u : Fin r → ConformalQFT.Test) : Measurable (weight u) :=
  Finset.measurable_prod _ fun i _ => (u i).continuous.measurable.comp (measurable_pi_apply i)

def scaledTests (Δ t : ℝ) (u : Fin r → ConformalQFT.Test) := fun i => scale Δ (-t) (u i)

lemma rescale_integral {Λ : ℝ} (hΛ : 0 < Λ) (Δ t : ℝ) (u : ConformalQFT.Test) (φ : Sm) :
    (∫ x, Λ^Δ * eval φ (Λ • x) * scale Δ t u x) =
      ∫ x, (Λ * Real.exp t)^Δ * eval φ ((Λ * Real.exp t) • x) * u x := by
  let R := Real.exp t
  have hR : 0 < R := Real.exp_pos _
  let G := fun x => Λ^Δ * eval φ (Λ • x) * scale Δ t u x
  have he : (∫ x, G x) = R^3 * ∫ x : R3, G (R • x) := by
    rw [Measure.integral_comp_smul volume G R,show Module.finrank ℝ R3 = 3 by simp,
      abs_of_pos (by positivity),smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  rw [he,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [G]
  rw [Abstract.scale_apply,inv_smul_smul₀ hR.ne',smul_smul,Real.mul_rpow hΛ.le hR.le,
    Real.rpow_sub hR,Real.rpow_ofNat]
  unfold R
  field_simp

lemma time_scale (P : Plan N) (n k : ℕ) :
    (P.L:ℝ)^(n+k) * Real.exp (-(k*Real.log P.L)) = (P.L:ℝ)^n := by
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans P.L1),pow_add,mul_assoc,
    mul_inv_cancel₀ (pow_pos (zero_lt_one.trans P.L1) _).ne',mul_one]

namespace Mark
open Limit (weightAt)
local notation "Δ" => scalingDimension ε

lemma tilted_meas (d : Limit.PointCase F U ν) (n k l r q : ℕ) (hf : HasCompactSupport f) :
    Measurable (fun x : Fin r → R3 => tiltedPoint d.data n k l x f q) := by
  have := (d.data.law (n+k) l q).1
  have hw := Limit.weightAt_meas D Δ g m P.odd.pos (n+k) l hf q
  exact ((hw.comp measurable_snd).mul (Point.fields_meas r Δ ((P.L:ℝ)^n))
    ).stronglyMeasurable.integral_prod_right' (ν := d.data.gaussian (n+k) l q) |>.measurable.div_const _

lemma tilted_size (d : Limit.PointCase F U ν) (n k l : ℕ) (hr : 0 < r)
    (hf : HasCompactSupport f) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ q (x : Fin r → R3),
      (∫ φ, ‖weightAt D Δ g m P.L (n+k) l f q φ * Point.fields Δ ((P.L:ℝ)^n) x φ‖
        ∂d.data.gaussian (n+k) l q) ≤ H * ∫ φ, weightAt D Δ g m P.L (n+k) l f q φ
        ∂d.data.gaussian (n+k) l q := by
  let γ := d.data.gaussian (n+k) l
  let W := weightAt D Δ g m P.L (n+k) l
  let Z := fun (u : ConformalQFT.Test) q => ∫ φ, W u q φ ∂γ q
  let c := Point.normalization P ε n r
  have h₄ : HasCompactSupport ((4:ℝ) • f : ConformalQFT.Test) :=
    HasCompactSupport.smul_left (f := fun _ => (4:ℝ)) hf
  obtain ⟨H,hH,hb⟩ := Point.raw_bound d.toWardCase (n+k) l (n := r+r) (by omega) ⟨r,rfl⟩
  obtain ⟨K,hK⟩ := ((Limit.cut_moments d.ready.2.2.2.1 F.critical d.positive
    (d.data.witness (n+k) l)).2 _ h₄).bddAbove_range
  refine ⟨1+c^2*H+|K|,by positivity,fun q x => ?_⟩
  have law := d.data.law (n+k) l q
  have := law.1
  have h₀ : HasCompactSupport (0 : ConformalQFT.Test) := HasCompactSupport.zero
  have hi₀ : Integrable (W 0 q) (γ q) := Limit.weight_int P.odd.pos d.positive law h₀ m
  have hi₄ : Integrable (W ((4:ℝ) • f) q) (γ q) := Limit.weight_int P.odd.pos d.positive law h₄ m
  have hp : 0 < Z 0 q := integral_exp_pos hi₀
  have hZ : Z 0 q ≤ Z f q := by
    simp only [Z,W,Limit.weightAt_zero]
    exact Limit.gibbs_jensen P.odd.pos d.positive law m _ (bareSource_BC (scale_pos A _) Δ hf)
  have hZ₄ : Z ((4:ℝ) • f) q ≤ |K| * Z 0 q := by
    have h : Abstract.lap (d.data.cut (n+k) l q) ((4:ℝ) • f) ≤ |K| :=
      (hK (Set.mem_range_self q)).trans (le_abs_self _)
    rw [Abstract.lap,(cut_laplace P.odd.pos d.positive (d.data.witness (n+k) l q) law h₄).2] at h
    apply (div_le_iff₀ hp).mp
    simpa only [Z,W,Limit.weightAt_zero] using! h
  let y := fun i => Limit.barePoint ((P.L:ℝ)^n) (x i)
  let Y := Point.fields Δ ((P.L:ℝ)^n) x
  have he (φ) : Y φ ^ 2 = c^2 * Limit.productAt (Fin.append y y) φ := by
    simp only [Y,Point.fields,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      Limit.productAt,Fin.prod_univ_add,Fin.append_left,Fin.append_right,mul_pow]
    rw [sq (∏ i, eval φ ((P.L:ℝ)^n • x i))]
    rfl
  obtain ⟨_,_,hG⟩ := Limit.gaussian_GF P.odd.pos (Initial.dim_lower A) law
  have hi := Limit.product_int (Limit.weight_um P.odd.pos d.positive law hG h₀ m)
    hG.um (Fin.append y y)
  have hi₂ : Integrable (fun φ => W 0 q φ * Y φ ^ 2) (γ q) := by
    simp_rw [he,mul_left_comm _ (c^2)]
    exact hi.const_mul _
  have hZ₂ : (∫ φ, W 0 q φ * Y φ^2 ∂γ q) ≤ c^2 * H * Z 0 q := by
    simp_rw [he,mul_left_comm _ (c^2),integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp
      ((le_abs_self _).trans (hb q (Fin.append y y)))) (sq_nonneg _)
  refine (integral_mono (field_int d n k l q x hf).norm ((hi₀.add hi₂).add hi₄)
    (fun φ => ?_)).trans ?_
  · let t := Real.exp (FluctuationLaw.smearSource (bareSource ((P.L:ℝ)^(n+k)) Δ f) φ)
    have ht : 0 < t := Real.exp_pos _
    have hw : W f q φ = W 0 q φ * t := by
      rw [show W 0 q φ = _ from Limit.weightAt_zero ..]
      unfold W
      rw [weightAt,gibbs,Real.exp_add]
    have hw' : 0 < W 0 q φ := Real.exp_pos _
    change ‖W f q φ * Y φ‖ ≤ W 0 q φ + W 0 q φ * Y φ^2 + W ((4:ℝ) • f) q φ
    rw [hw,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos hw' ht),mul_assoc,
      show W ((4:ℝ) • f) q φ = W 0 q φ * t^4 from Limit.weight_four ..]
    exact (mul_le_mul_of_nonneg_left (show t * |Y φ| ≤ 1 + Y φ^2 + t^4 by
      nlinarith [sq_nonneg (t - |Y φ|),sq_abs (Y φ),sq_nonneg (t^2-1)]) hw'.le).trans_eq (by ring)
  rw [integral_add' (hi₀.add hi₂) hi₄,integral_add' hi₀ hi₂]
  refine (add_le_add (add_le_add le_rfl hZ₂) hZ₄).trans ?_
  exact (le_of_eq (by unfold Z; ring)).trans
    (mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 1+c^2*H+|K|))

lemma tilted_bound (d : Limit.PointCase F U ν) (n k l : ℕ) (hr : 0 < r) (hf : HasCompactSupport f) :
    ∃ H ≥ (0:ℝ), ∀ q (x : Fin r → R3), |tiltedPoint d.data n k l x f q| ≤ H := by
  obtain ⟨H,hH,hh⟩ := tilted_size d n k l hr hf
  refine ⟨H,hH,fun q x => ?_⟩
  have law := d.data.law (n+k) l q
  have := law.1
  have hp : 0 < ∫ φ, weightAt D Δ g m P.L (n+k) l f q φ ∂d.data.gaussian (n+k) l q :=
    integral_exp_pos (Limit.weight_int P.odd.pos d.positive law hf m)
  rw [tiltedPoint,Limit.sample,Limit.avg,abs_div,abs_of_pos hp,div_le_iff₀ hp,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (hh q x)

end Mark
end
end ConformalQFT.Radial
