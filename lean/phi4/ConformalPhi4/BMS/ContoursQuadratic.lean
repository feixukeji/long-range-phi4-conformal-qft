import ConformalPhi4.BMS.ContoursPotential

/-! 在平移后的 Q 上保留两个端点的共同衰减。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling QEstimate Extract CubeSobolev Classical
open private PotentialEstimate.coeff from ConformalPhi4.BMS.Potential
open private PEstimate.jet_exp_diff PEstimate.price PEstimate.price_two
  from ConformalPhi4.BMS.PBound
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
  {g m z : ℂ} {A B d b b' s h t Z r κ α K : ℝ}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

def Sixth (σ : ℕ) (hσ : 2 ≤ σ) (K κ : ℝ) : Prop :=
  ∀ {L : ℕ}, 0 < L → ∀ {X : Finset Blk}, IsPoly L 0 X → X.card ≤ 2 →
    ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ φ : Field σ hσ X,
      max 1 (s * directionNorm σ hσ X φ) ^ 6 ≤
        K * Real.exp (s^4 * quart φ / 8) * largeReg κ φ

lemma large_one (hk : 0 < κ) (φ : V) : 1 ≤ largeReg κ φ :=
  Real.one_le_exp (mul_nonneg hk.le (gradient_nn _))

lemma sixth_exists (hs : 4 ≤ σ) (hk : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ Sixth σ ((by decide : 2 ≤ 4).trans hs) K κ := by
  obtain ⟨K,hK,H⟩ := pointwise_field_bound 6 σ hs κ (1/8) hk (by norm_num)
  refine ⟨K+1,by positivity,?_⟩
  intro L hl Y hy h8 s hsp hs₁ φ
  have hv : (1/2 : ℝ≥0∞) ≤ volume (blockRegion Y \ ∅) := by
    obtain ⟨x,hx⟩ := hy.1.1
    rw [Set.sdiff_empty]
    refine le_trans (b := volume (cb x)) ?_ (measure_mono fun _ hz => Set.mem_biUnion hx hz)
    rw [cb_vol,ENNReal.div_le_iff (by simp) (by simp)]
    simp
  have hq := quart_nn φ
  have he := Real.one_le_exp (by positivity : 0 ≤ s^4 * quart φ / 8)
  rcases le_total 1 (s * directionNorm σ _ Y φ) with h|h
  · rw [max_eq_right h,mul_pow]
    have hu := H hl hy (h8.trans (by decide)) ∅ MeasurableSet.empty (Set.empty_subset _) hv
      (s^4) (by positivity) (pow_le_one₀ hsp.le hs₁) φ 6 le_rfl
    rw [Set.sdiff_empty,quart_full] at hu
    have hpow : (s^4) ^ (-(↑(6:ℕ):ℝ)/4) = (s^6)⁻¹ := by
      rw [← Real.rpow_natCast_mul hsp.le,show (↑(4:ℕ):ℝ)*(-↑(6:ℕ)/4) = -↑(6:ℕ) by norm_num,
        Real.rpow_neg hsp.le,Real.rpow_natCast]
    rw [hpow,show 1/8*s^4*quart φ = s^4*quart φ/8 by ring] at hu
    refine (mul_le_mul_of_nonneg_left hu (pow_nonneg hsp.le 6)).trans ?_
    rw [← mul_assoc,← mul_assoc,mul_left_comm (s^6),mul_inv_cancel₀ (by positivity),mul_one]
    gcongr
    · exact zero_le_one.trans (large_one hk _)
    · linarith
  · rw [max_eq_left h,one_pow]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) he) (large_one hk φ)

lemma gap_exp (hs : 4 ≤ σ) (W : Width n B d s h t) (G : Couplings B A d b b' g m)
    (hx : X.card ≤ 2) (ζ φ ξ : V) (hZ : 1 ≤ Z) (hz : q ζ ≤ Z) (hsh : s*h ≤ Z)
    (he : ξ = ζ+φ ∨ ξ = φ) (h₁ : s^4*quart ξ ≤ d*quart (ζ+φ)) (h₂ : s^4*quart ξ ≤ d*quart φ) :
    let u := s^4 * quart ξ
    let M := 4 * Real.exp (-(u/4))
    Bound n h φ (fun x => damp g m b (ζ+x) - damp g m b' x)
      (M * (PEstimate.price n * (gapFee B * t * Z^5 * (1+u)))) := by
  intro u M
  obtain ⟨hf,hg⟩ := endpoint hs W G hx ζ φ h₁ h₂
  have hA := gap_jets (n := n) hs hx W.big W.dp.le G.gnorm G.mnorm G.cov G.scaled
    W.hp hZ W.sp W.one hsh ζ φ ξ hz he
  have hg₀ := zero_le_one.trans (gapFee_one W.big)
  have hZ₀ := zero_le_one.trans hZ
  have hu : 0 ≤ u := mul_nonneg (by positivity) (quart_nn _)
  have hA' := hA.mono (show _ ≤ gapFee B * t * Z^5 * (1+u) from
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left W.rel hg₀) (by positivity)) (by positivity))
  refine ⟨mul_nonneg hf.nn (mul_nonneg (zero_le_two.trans (PEstimate.price_two _)) hA'.nn),
    hf.smooth.sub hg.smooth, ?_⟩
  refine PEstimate.jet_exp_diff W.hp.le hA'.nn hf.nn
    ((pot_smooth (n := n) hs g m b).comp (contDiff_const (c := ζ) |>.add contDiff_id))
    (pot_smooth hs g m b') hf.jet hg.jet ?_
  intro j hj
  unfold PotentialEstimate.coeff jetCoeff sharp
  rw [ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg W.hp.le _)]
  apply ENNReal.ofReal_le_ofReal
  have hv (i) : q (h • (v i).val) ≤ h := by
    rw [map_smul_eq_mul,Real.norm_of_nonneg W.hp.le]
    exact mul_le_of_le_one_right W.hp.le (v i).property
  have hi := hA'.bound j hj _ hv
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => h) (fun i => (v i).val),
    prod_const,card_univ,Fintype.card_fin,norm_smul,Real.norm_of_nonneg (pow_nonneg W.hp.le _)] at hi
  exact hi

def qFee (n : ℕ) (B K : ℝ) := (((n:ℝ)+1) * QEstimate.price n B * 9 * 2^6 * K)

lemma qFee_pos (n : ℕ) (hB : 1 ≤ B) (hK : 0 < K) : 0 < qFee n B K := by
  have := QEstimate.price_pos n hB
  unfold qFee; positivity

lemma shifted_q (hs : 4 ≤ σ) (W : Width n B d s h t) (G : Couplings B A d b b' g m)
    (hl : 0 < L) (hp : IsPoly L 0 X) (hx : X.card ≤ 2)
    (H : Sixth σ hσ K κ) {w : WeightedKernels} (hw : w.kernelNorm ≤ B)
    {D : Sm} (hc : CovBound B D) (he : EvenCov D)
    (ζ φ ξ : V) (hZ : 1 ≤ Z) (hz : q ζ ≤ Z) (hsh : s*h ≤ Z)
    (hξ : ξ = ζ+φ ∨ ξ = φ) :
    Bound n h φ (fun ψ => localQ L 0 g D w (ζ+ψ))
      (qFee n B K * t^2 * Z^6 * Real.exp (s^4*quart ξ/8) * largeReg κ ξ) := by
  let U := max 1 (s*q ξ)
  have hu : 1 ≤ U := le_max_left _ _
  have hsp := W.sp
  have hzp := zero_lt_one.trans_le hZ
  have hu' := zero_lt_one.trans_le hu
  let R := 2*Z*U/s
  have h₁ : Z ≤ Z*U := le_mul_of_one_le_right hzp.le hu
  have h₂ : U ≤ Z*U := le_mul_of_one_le_left hu'.le hZ
  have hr : 1 ≤ R := (le_div_iff₀ hsp).mpr (by linarith [W.one])
  have hh : h ≤ R := (le_div_iff₀ hsp).mpr (by linarith)
  have he' : q (ζ+φ) ≤ R := by
    have h₃ : s*q ξ ≤ U := le_max_right ..
    rw [show R = _ / s from rfl,le_div_iff₀' hsp]
    rcases hξ with hξ|hξ
    · rw [← hξ]; linarith
    · have hv := mul_le_mul_of_nonneg_left (map_add_le_add q ζ φ) hsp.le
      have hsζ := (mul_le_of_le_one_left (apply_nonneg q ζ) W.one).trans hz
      rw [hξ] at h₃
      linarith
  have hq := to_bound W.hp (local_jets n (trace_bound_uniform hs) hl hp hx W.big hw hc he
    (ζ+φ) g hr hh he')
  have hq' : Bound n h φ (fun ψ => localQ L 0 g D w (ζ+ψ))
      (((n:ℝ)+1)*(QEstimate.price n B * ‖g‖^2 * R^6)) := by
    refine ⟨hq.nn,hq.smooth.comp (contDiff_const.add contDiff_id),?_⟩
    simpa only [fieldJet,iteratedFDeriv_comp_add_left] using hq.jet
  refine hq'.mono ?_
  have hpr := QEstimate.price_pos n W.big
  have hd := W.dp
  calc
    _ ≤ ((n:ℝ)+1)*(QEstimate.price n B * (3*d)^2 * R^6) := by gcongr; exact G.gnorm
    _ = ((n:ℝ)+1)*QEstimate.price n B * 9 * 2^6 * (d/s^3)^2 * Z^6 * U^6 := by
      unfold R; field_simp; ring
    _ ≤ ((n:ℝ)+1)*QEstimate.price n B * 9 * 2^6 * t^2 * Z^6 *
        (K * Real.exp (s^4*quart ξ/8) * largeReg κ ξ) := by
      have hq₆ := H hl hp hx s hsp W.one ξ
      exact mul_le_mul (by gcongr; exact W.rel) hq₆ (by positivity)
        (by have := W.tp; positivity)
    _ = _ := by unfold qFee; ring

def quadratic (L : ℕ) (g m : ℂ) (D : Sm) (w : WeightedKernels) (b b' : ℝ)
    (z : ℂ) (ζ ψ : V) :=
  let Q := localQ L 0 g D w (ζ+ψ)
  z^2*(Q*damp g m b' ψ) + z^3*(Q*(damp g m b (ζ+ψ) - damp g m b' ψ))

def activityFee (n : ℕ) (B K : ℝ) :=
  4*qFee n B K * 8 * (1 + PEstimate.price n * gapFee B)

lemma activityFee_pos (n : ℕ) (hB : 1 ≤ B) (hK : 0 < K) : 0 < activityFee n B K := by
  have := qFee_pos n hB hK
  have := zero_lt_two.trans_le (PEstimate.price_two n)
  have := zero_lt_one.trans_le (gapFee_one hB)
  unfold activityFee; positivity

lemma decay8 (u : ℝ) : Real.exp (u/8) * Real.exp (-(u/4)) * (1+u) ≤ 8 := by
  rw [← Real.exp_add,show u/8 + -(u/4) = -(u/8) by ring,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (u/8)]

theorem activity_point (hs : 4 ≤ σ) (W : Width n B d s h t) (G : Couplings B A d b b' g m)
    (hl : 0 < L) (hp : IsPoly L 0 X) (hx : X.card ≤ 2)
    (hK : 0 < K) (H : Sixth σ hσ K κ) {w : WeightedKernels} (hw : w.kernelNorm ≤ B)
    {D : Sm} (hc : CovBound B D) (he : EvenCov D)
    (ζ φ ξ : V) (hZ : 1 ≤ Z) (hz : q ζ ≤ Z) (hsh : s*h ≤ Z)
    (hξ : ξ = ζ+φ ∨ ξ = φ) (h₁ : s^4*quart ξ ≤ d*quart (ζ+φ)) (h₂ : s^4*quart ξ ≤ d*quart φ)
    (hr : 0 < r) (hzt : ‖z‖*t ≤ r) :
    Bound n h φ (quadratic L g m D w b b' z ζ)
      (activityFee n B K * powers r * Z^15 * largeReg κ ξ) := by
  have hq := shifted_q hs W G hl hp hx H hw hc he ζ φ ξ hZ hz hsh hξ
  have h₀ := (endpoint hs W G hx ζ φ h₁ h₂).2
  have hd := gap_exp hs W G hx ζ φ ξ hZ hz hsh hξ h₁ h₂
  refine ((scale_bound W.hp (hq.mul h₀ W.hp.le) (z^2)).add
    (scale_bound W.hp (hq.mul hd W.hp.le) (z^3))).mono ?_
  let u := s^4*quart ξ
  let F := qFee n B K
  let P := PEstimate.price n * gapFee B
  let G' := largeReg κ ξ
  have hu : 0 ≤ u := mul_nonneg (by positivity) (quart_nn ξ)
  have hf : 0 < F := qFee_pos n W.big hK
  have hp' : 0 < P := mul_pos (zero_lt_two.trans_le (PEstimate.price_two _))
    (zero_lt_one.trans_le (gapFee_one W.big))
  have hg : 0 < G' := Real.exp_pos _
  have hzp := zero_lt_one.trans_le hZ
  have ht := W.tp
  have hpow₁ : (‖z‖*t)^2 ≤ powers r := (pow_le_pow_left₀ (by positivity) hzt 2).trans
    (by unfold powers; linarith [show 0 ≤ r^3 by positivity])
  have hpow₂ : (‖z‖*t)^3 ≤ powers r := (pow_le_pow_left₀ (by positivity) hzt 3).trans
    (le_add_of_nonneg_left (by positivity))
  have hdec := decay8 u
  have hdec' := (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hu)).trans hdec
  have := powers_pos hr
  rw [norm_pow,norm_pow]
  calc
    _ = 4*F*(‖z‖*t)^2*Z^6*G'*(Real.exp (u/8)*Real.exp (-(u/4))) +
        4*F*P*(‖z‖*t)^3*Z^11*G'*(Real.exp (u/8)*Real.exp (-(u/4))*(1+u)) := by
          unfold u F P G'; ring
    _ ≤ 4*F*powers r*Z^15*G'*8 + 4*F*P*powers r*Z^15*G'*8 := by
      gcongr _ * ?_ * ?_ * _ * ?_ + _ * ?_ * ?_ * _ * ?_ <;> first
        | assumption
        | exact pow_le_pow_right₀ hZ (by decide)
    _ = _ := by unfold activityFee F P G'; ring

end
end ConformalPhi4.BMS.Order.Interpolation
