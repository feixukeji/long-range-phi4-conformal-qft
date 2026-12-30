import ConformalQFT.MeshContourShift
import ConformalQFT.MeshContourP
import ConformalPhi4.BMS.ContoursData

/-! The quadratic mesh activity along the complex interpolation. The
common quartic decay at both endpoints absorbs the growth of the shifted
quadratic term and the extra fourth moment in the exponential difference. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Interpolation
  BMS.Order.Extract
open scoped ENNReal ContDiff
open private PotentialEstimate.coeff from ConformalPhi4.BMS.Potential
open private PEstimate.jet_exp_diff PEstimate.price PEstimate.price_two
  from ConformalPhi4.BMS.PBound

variable {M n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {g m z : ℂ} {A B d b b' s h t Z r κ K : ℝ}

noncomputable def quad (M L : ℕ) (g m : ℂ) (D : Site → ℝ) (w : Kernels) (b b' : ℝ) (z : ℂ)
    (ζ ψ : BMS.Field σ hσ X) :=
  let q := meshQ M L 0 g D w (ζ+ψ)
  let v := Complex.exp (-meshPotential M ∅ g m b (ζ+ψ))
  let e := Complex.exp (-meshPotential M ∅ g m b' ψ)
  z^2*(q*e) + z^3*(q*(v-e))

noncomputable def meshFee (n : ℕ) (B K : ℝ) := 4*shiftFee n B K * 8 * (1 + PEstimate.price n * gapFee B)

lemma meshFee_pos (n : ℕ) (hB : 1 ≤ B) (hK : 0 < K) : 0 < meshFee n B K := by
  have := shiftFee_pos n hB hK
  have := zero_lt_two.trans_le (PEstimate.price_two n)
  have := zero_lt_one.trans_le (gapFee_one hB)
  unfold meshFee
  positivity

private lemma exp_diff_bound {a C : ℝ} {φ : BMS.Field σ hσ X} {f f' : BMS.Field σ hσ X → ℂ}
    (hh : 0 < h) (hf : ContDiff ℝ n f) (hf' : ContDiff ℝ n f')
    (hv : Bound n h φ (fun ψ => Complex.exp (f ψ)) C)
    (he : Bound n h φ (fun ψ => Complex.exp (f' ψ)) C)
    (hd : QEstimate.Jets (directionNorm σ hσ X) φ h n a (fun ψ => f ψ - f' ψ)) :
    Bound n h φ (fun ψ => Complex.exp (f ψ) - Complex.exp (f' ψ)) (C * (PEstimate.price n * a)) := by
  refine ⟨mul_nonneg hv.nn (mul_nonneg (zero_le_two.trans (PEstimate.price_two _)) hd.nn),
    hv.smooth.sub he.smooth, PEstimate.jet_exp_diff hh.le hd.nn hv.nn hf hf' hv.jet he.jet ?_⟩
  intro j hj
  unfold PotentialEstimate.coeff jetCoeff sharp
  rw [ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hh.le _)]
  apply ENNReal.ofReal_le_ofReal
  have hdir (i) : directionNorm σ hσ X (h • (v i).val) ≤ h := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg hh.le]
    exact mul_le_of_le_one_right hh.le (v i).property
  have hbound := hd.bound j hj _ hdir
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => h) (fun i => (v i).val),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hh.le _)] at hbound
  exact hbound

set_option maxHeartbeats 1500000 in
theorem activity_point (hM : Odd M) (hs : 4 ≤ σ) (W : Width n B d s h t) (G : Couplings B A d b b' g m)
    (hl : 0 < L) (hp : IsPoly L 0 X) (hx : X.card ≤ 2)
    (hK : 0 < K) (H : sixth σ hσ K κ) {w : Kernels} (hw : KernelBound M B w)
    {D : Site → ℝ} (hc : Mesh.CovBound M B D)
    (ζ φ ξ : BMS.Field σ hσ X) (hZ : 1 ≤ Z) (hz : directionNorm σ hσ X ζ ≤ Z) (hsh : s*h ≤ Z)
    (hξ : ξ = ζ+φ ∨ ξ = φ) (h₁ : s^4*quartic M ∅ ξ ≤ d*quartic M ∅ (ζ+φ))
    (h₂ : s^4*quartic M ∅ ξ ≤ d*quartic M ∅ φ)
    (hr : 0 < r) (hzt : ‖z‖*t ≤ r) :
    Bound n h φ (quad M L g m D w b b' z ζ) (meshFee n B K * powers r * Z^15 * largeReg κ ξ) := by
  let u := s^4 * quartic M ∅ ξ
  have hu : 0 ≤ u := by unfold u quartic; positivity
  have hzp := zero_lt_one.trans_le hZ
  have hfee := zero_lt_one.trans_le (gapFee_one W.big)
  have hq := Contour.shifted_q hM hs W G hl hp hx H hw hc ζ φ ξ hZ hz hsh hξ
  obtain ⟨hv, he⟩ := Contour.endpoint hM hs W G hx ζ φ h₁ h₂
  have hgap := Contour.gap_jets (n := n) hM hs hx W.big W.dp.le G.gnorm G.mnorm G.cov G.scaled
    W.hp hZ W.sp W.one hsh ζ φ ξ hz hξ
  have hgap' := hgap.mono (show _ ≤ gapFee B * t * Z^5 * (1+u) from
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left W.rel hfee.le) (by positivity)) (by positivity))
  have hpot (c : ℝ) : ContDiff ℝ n (fun ψ : BMS.Field σ hσ X => -meshPotential M ∅ g m c ψ) :=
    (contDiff_infty.mp (potential_smooth hM hs ∅ g m c) n).neg
  have hd := exp_diff_bound W.hp ((hpot b).comp (contDiff_const (c := ζ) |>.add contDiff_id))
    (hpot b') hv he hgap'
  refine ((scale_bound W.hp (hq.mul he W.hp.le) (z^2)).add
    (scale_bound W.hp (hq.mul hd W.hp.le) (z^3))).mono ?_
  let F := shiftFee n B K
  let P := PEstimate.price n * gapFee B
  let R := largeReg κ ξ
  have hf : 0 < F := shiftFee_pos n W.big hK
  have hp' : 0 < P := mul_pos (zero_lt_two.trans_le (PEstimate.price_two n)) hfee
  have hR : 0 < R := Real.exp_pos _
  have ht := W.tp
  have hpow₂ : (‖z‖*t)^2 ≤ powers r := (pow_le_pow_left₀ (by positivity) hzt 2).trans
    ((le_add_of_nonneg_left hr.le).trans (le_add_of_nonneg_right (by positivity)))
  have hpow₃ : (‖z‖*t)^3 ≤ powers r := (pow_le_pow_left₀ (by positivity) hzt 3).trans
    (le_add_of_nonneg_left (by positivity))
  have hdec := decay8 u
  have hdec' := (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hu)).trans hdec
  have := powers_pos hr
  rw [norm_pow, norm_pow]
  calc
    _ = 4*F*(‖z‖*t)^2*Z^6*R*(Real.exp (u/8)*Real.exp (-(u/4))) +
        4*F*P*(‖z‖*t)^3*Z^11*R*(Real.exp (u/8)*Real.exp (-(u/4))*(1+u)) := by
      unfold u F P R
      ring
    _ ≤ 4*F*powers r*Z^15*R*8 + 4*F*P*powers r*Z^15*R*8 := by
      gcongr _ * ?_ * ?_ * _ * ?_ + _ * ?_ * ?_ * _ * ?_ <;> first
        | assumption
        | exact pow_le_pow_right₀ hZ (by decide)
    _ = _ := by unfold meshFee F P R; ring

end ConformalQFT.Lattice.Mesh.Contour
