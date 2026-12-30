import ConformalPhi4.UV.Marked.Layers
import ConformalPhi4.PremiseCovariancePointwise

/-! 移位单层涨落。源放大 2^(d+2) 之后仍由场尺度 L^(−dΔ)
支付。单层在下一层的坐标中只需中央 27 个块。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {n d j i : ℕ} {f : Test} {u : Sm} {M : ℝ}

def amp (P : Plan N) (e : ℝ) (n : ℕ) := ((P.L:ℝ)^n)^scalingDimension e

lemma amp_pos (P : Plan N) (e : ℝ) (n : ℕ) : 0 < amp P e n :=
  Real.rpow_pos_of_pos (pow_pos (zero_lt_one.trans P.L1) n) _

lemma amp_add (P : Plan N) (e : ℝ) (n d : ℕ) :
    amp P e (n+d) = amp P e n * amp P e d := by
  have hl := zero_lt_one.trans P.L1
  unfold amp
  rw [pow_add,Real.mul_rpow (pow_pos hl _).le (pow_pos hl _).le]

lemma amp_ge (O : Orbit P e) (d : ℕ) : (2:ℝ)^d ≤ amp P e d := by
  have hd : 1/2 ≤ scalingDimension e := by rw [← O.S.M.delta]; linarith [O.S.delta_bounds.1]
  have hk : (2:ℝ) ≤ (P.L:ℝ)^scalingDimension e := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le P.L1.le hd)
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [P.large])
  unfold amp
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm (d:ℝ),Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (by norm_num) hk _

lemma toll_bound (O : Orbit P e) (n d : ℕ) :
    (toll d)⁻¹ * amp P e n ≤ 4 * amp P e (n+d) := by
  have ht : (toll d)⁻¹ = 4*2^d := by simp [toll,pow_add]; ring
  rw [amp_add,ht,mul_assoc,mul_comm ((2:ℝ)^d)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (amp_ge O d)
    (amp_pos P e n).le) (by norm_num)

lemma scale_eval (O : Orbit P e) (i : ℕ) (u : Sm) (x : E3) :
    (O.scale i u:E3 → ℝ) x = amp P e i * (u:E3 → ℝ) (((P.L:ℝ)^i) • x) := by
  rw [Orbit.scale,lv,scl_apply,Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_natCast]
  rfl

lemma source_mass (P : Plan N) (e : ℝ) (n : ℕ) (f : Test) :
    (∫ y, |(source P.L (scalingDimension e) n f : E3 → ℝ) y|) =
      amp P e n * Volume.mass (f ∘ euclid) := by
  have hr := pow_pos (zero_lt_one.trans P.L1) n
  let b := ((P.L:ℝ)^n)⁻¹
  have hb : 0 < b := inv_pos.mpr hr
  simp only [source,scl_apply,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hr) (3-scalingDimension e))]
  rw [integral_const_mul,Measure.integral_comp_smul volume (fun z => |(raw f:E3 → ℝ) z|) b,
    show Module.finrank ℝ E3 = 3 by simp,abs_of_pos (inv_pos.mpr (pow_pos hb _)),smul_eq_mul,← mul_assoc]
  have he : b^(3-scalingDimension e)*(b^3)⁻¹ = amp P e n := by
    rw [Real.rpow_sub hb,Real.rpow_ofNat,amp]
    unfold b; rw [Real.inv_rpow hr.le]
    field_simp
  erw [he]; rfl

lemma raw_off (hf : InBall 1 f) (P : Plan N) (e : ℝ) (n : ℕ) {x : E3}
    (hx : (P.L:ℝ)^n < ‖x‖) : (source P.L (scalingDimension e) n f : E3 → ℝ) x = 0 := by
  have hl := pow_pos (zero_lt_one.trans P.L1) n
  rw [source_eq,fU,hf _ ?_,mul_zero]
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,lt_inv_mul_iff₀ hl,mul_one]
  exact hx.trans_le (toLp_ge _)

lemma raw_seen (hf : InBall 1 f) (_H : Ready W w e) (O : Orbit P e) (hn : n < j) :
    seen (W.data O.S) j (source P.L (scalingDimension e) n f) :=
  ⟨source_compact P e n hf.compact,fun _ hx => raw_off hf P e n
    ((pow_le_pow_right₀ P.L1.le (by omega : n ≤ j-1)).trans_lt hx)⟩

abbrev shellShift (H : Ready W w e) (O : Orbit P e) (n i : ℕ) (f : Test) :=
  singleShift (H.volumeData O) i (source P.L (scalingDimension e) n f)

lemma shell_off (H : Ready W w e) (O : Orbit P e) (hf : InBall 1 f)
    (hn : n ≤ i) {x : E3} (hx : (1:ℝ)+1/4 < ‖x‖) :
    (O.scale (i+1) (shellShift H O n i f) : E3 → ℝ) x = 0 := by
  rw [scale_eval,shellShift,single_eval _ (source_compact P e n hf.compact)]
  refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (ae_of_all _ fun y => ?_))
  by_cases hy : ‖y‖ ≤ (P.L:ℝ)^n
  swap
  · exact mul_eq_zero_of_left (raw_off hf P e n (lt_of_not_ge hy)) _
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  change noiseGamma O.S.D P.L i (((P.L:ℝ)^i)⁻¹ • (y-((P.L:ℝ)^(i+1)) • x)) = 0
  apply noiseGamma_euclidean_support _ (by have := P.L180; omega)
  refine le_trans ?_ (toLp_ge _)
  have hL := zero_lt_one.trans P.L1
  rw [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ (pow_pos hL i),norm_sub_rev]
  refine le_trans ?_ (norm_sub_norm_le _ y)
  rw [norm_smul,Real.norm_of_nonneg (by positivity),pow_succ]
  have hl : (4:ℝ) ≤ P.L := by linarith [P.large]
  have h1 := hy.trans (pow_le_pow_right₀ P.L1.le hn)
  have h2 : (P.L:ℝ)+1 ≤ P.L*‖x‖ := by nlinarith
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (pow_pos hL i).le]

def jetCost (O : Orbit P e) (a : Fin 3 → ℕ) :=
  2 * (O.S.D.cS [] * O.S.D.cS (wd a))

lemma single_derivative (H : Ready W w e) (O : Orbit P e) (i : ℕ)
    (a : Fin 3 → ℕ) (z : E3) :
    |(pa a (singleBand (H.volumeData O) i) : E3 → ℝ) z| ≤
      ((amp P e i)⁻¹)^2 * (((P.L:ℝ)^i)⁻¹)^(a 0+a 1+a 2) * jetCost O a := by
  have hp := pow_pos (zero_lt_one.trans P.L1) i
  let r := ((P.L:ℝ)^i)⁻¹
  let Γ := noiseGammaSmooth O.S.D O.S.par P.odd P.L180 i
  have he : singleBand (H.volumeData O) i =
      scl (((amp P e i)⁻¹)^2) (-r) Γ := by
    change scl ((((P.L:ℝ)^i)^(-O.S.D.Δ))^2) _ Γ = _
    rw [O.S.M.delta,Real.rpow_neg hp.le]; rfl
  rw [he,pa_scl,scl_apply,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_pow,abs_neg,
    abs_of_pos (show 0 < r from inv_pos.mpr hp),pa_wd]
  exact mul_le_mul_of_nonneg_left (noiseGamma_pw_sup O.S.D O.S.par P.odd P.L180
    O.S.delta_bounds.1 O.S.delta_bounds.2 i (wd a) _) (by positivity)

end
end ConformalPhi4.Flow.FC.UV.Marked
