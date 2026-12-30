import ConformalPhi4.BMS.ContoursData

/-! 将 P、Q 和余项组合成一般涨落步的输入。参数可任意大时只取有限性；
落在轮廓上时取定量界。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling StepReg Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
attribute [local irreducible] QEstimate.count

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
  {K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η h r α K J : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {star : Bool} {z : ℂ}
local notation "V" => Field σ hσ X

def degree (star : Bool) (η : ℝ) : ℝ := if star then 11/4 - η else 3/4 - η

structure Fits (star : Bool) (d η : ℝ) (z : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  first : ‖z‖ * d ^ tilt star ≤ r
  cube : ‖z‖ ^ 3 * d ^ degree star η ≤ r^3

lemma fits_any (star : Bool) (hd : 0 < d) (η : ℝ) (z : ℂ) : ∃ r, Fits star d η z r := by
  let a := ‖z‖ * d ^ tilt star
  let b := ‖z‖ ^ 3 * d ^ degree star η
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨1+a+b,by positivity,show a ≤ _ from by linarith,?_⟩
  exact le_trans (by linarith : b ≤ 1+a+b) (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0))

lemma fit_disk (hd : d ∈ Set.Ioc (0:ℝ) 1) (hr : 0 < r) {a : ℝ} (h₁ : a ≤ tilt star)
    (h₂ : a * 3 ≤ degree star η) (hz : ‖z‖ ≤ r * d ^ (-a)) : Fits star d η z r := by
  have hp := hd.1
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hz
  refine ⟨hr, (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp hd.2 h₁) (norm_nonneg z)).trans hz,?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hz 3)
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp hd.2 (by simpa using h₂)) (by positivity)

lemma size_add {F U : V → V → ℂ} (hf : ∀ ζ, ContDiff ℝ n (F ζ)) (hu : ∀ ζ, ContDiff ℝ n (U ζ))
    (hh : 0 < h) :
    Fluct.size star n h κ α (fun ζ φ => F ζ φ + z^3 * U ζ φ) ≤
      Fluct.size star n h κ α F + ENNReal.ofReal (‖z‖^3) * Fluct.size star n h κ α U := by
  have h (ζ φ : V) :
      fieldJet n h (fun x => F ζ x + z^3 * U ζ x) (Fluct.evalAt star φ) /
        ENNReal.ofReal (Fluct.reg star κ α ζ φ) ≤
        Fluct.size star n h κ α F + ENNReal.ofReal (‖z‖^3) * Fluct.size star n h κ α U := by
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (Fluct.reg_pos ..)).ne' ENNReal.ofReal_ne_top,
      add_mul,mul_assoc,← norm_pow]
    refine (StepReg.jet_add (hf ζ) (contDiff_const.mul (hu ζ)) _ _).trans
      (add_le_add (Fluct.jet_size ..) ?_)
    exact (Fluct.jet_mul hh.le contDiff_const (hu ζ) _).trans
      (mul_le_mul (Fluct.jet_const ..) (Fluct.jet_size ..) zero_le zero_le)
  cases star
  · exact iSup_le fun ζ => iSup_le (h ζ)
  · exact iSup_le fun ζ => h ζ 0

def liftedR (u : StepInput σ hσ) (X : Finset Blk) (ζ φ : Field σ hσ X) := u.R X (ζ + φ)

def quad (D : CovarianceData K₁ σ L ε) (u : StepInput σ hσ) (z : ℂ) (X : Finset Blk) :=
  quadratic (hσ := hσ) (X := X) L u.g u.m D.C u.w (D.cov.C 0) (ctAt L ε D.cov) z

lemma activity_eq (D : CovarianceData K₁ σ L ε) (u : StepInput σ hσ) (z : ℂ) (X : Finset Blk) :
    activity L ε D.cov u z X = fun ζ φ => quad D u z X ζ φ + z^3 * liftedR u X ζ φ := by
  funext ζ φ
  unfold activity stepInputK quad quadratic damp pot liftedR
  dsimp only [CovarianceData.cov]
  ring

def oneP (L : ℕ) (ε : ℝ) (D : Cov) (u : StepInput σ hσ) (z : ℂ) (l : Blk) :=
  single (hσ := hσ) (l := l) u.g u.m (D.C 0) (ctAt L ε D) z

def inputSum (star : Bool) (n L : ℕ) (ε h κ α : ℝ) (D : Cov) (u : StepInput σ hσ) (z : ℂ) :=
  polymerNorm L 0 0 (fun X => Fluct.size star n h κ α (activity L ε D u z X)) +
    ⨆ l : {l : Blk // l.lev = 0}, Fluct.size star n h κ α (oneP L ε D u z l.val)

def inputFee (n L : ℕ) (K₁ K₀ A K J : ℝ) :=
  qPrice n L K₁ A K J + (A+K₀*(2*A)) + pPrice n K₁ A J

lemma fee_pos (hA : 0 < A) (hK₀ : 0 < K₀) (T : Costs σ L κ κ' K J)
    (hL : 0 < L) (n : ℕ) (K₁ : ℝ) : 0 < inputFee n L K₁ K₀ A K J := by
  have hp := pFee_pos n (big K₁ A) hA
  have hq := activityFee_pos n (big K₁ A) T.kp
  have hJ := T.jp
  have hc := QEstimate.cap_pos hL 0
  unfold inputFee qPrice pPrice QEstimate.total
  positivity

namespace Setup
variable (H : Setup n σ L hσ K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η D M u)
    (T : Costs σ L κ κ' K J)
local notation "h₀" => activityRadius c d
local notation "t₀" => referenceRadius L ε
local notation "w" => width star L ε c d
local notation "α₀" => fluctuationStrength L ε κ'
include H

lemma Rpoly (star : Bool) :
    polymerNorm L 0 0 (fun X => Fluct.size star n (width star L ε c d) κ α₀ (liftedR u X)) ≤
      ENNReal.ofReal ((A+K₀*(2*A))*d^degree star η) := by
  let f := fun X => fieldNorm n h₀ κ (u.R X)
  let g := fun X => zeroFieldNorm n t₀ (u.R X)
  have hd := H.hd.1
  have ha := H.ha
  have hK := H.h₀
  have hα := H.αp
  have hf : polymerNorm L 0 0 f ≤ ENNReal.ofReal (A*d^(3/4-η)) := H.input.activity
  have hg : polymerNorm L 0 0 g ≤ ENNReal.ofReal (A*d^(11/4-η)) := H.input.zeroActivity
  cases star
  · refine (polymerNorm_mono_poly (v := f) ?_).trans (hf.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity))))
    intro Y _
    refine iSup_le fun ζ => iSup_le fun φ => ?_
    have hh (v : Field σ hσ Y) := large_one H.hk v
    have hfl : 1 ≤ fluctReg κ α₀ ζ := one_le_mul_of_one_le_of_one_le (hh _)
      (Real.one_le_exp (mul_nonneg hα.le (CubeSobolev.mass_nn _)))
    have he : largeReg κ (ζ+φ) ≤ jointReg κ α₀ ζ φ :=
      (le_mul_of_one_le_right (zero_le_one.trans (hh _)) (hh φ)).trans
      (le_mul_of_one_le_right (zero_le_one.trans (one_le_mul_of_one_le_of_one_le (hh _) (hh _))) hfl)
    change fieldJet n h₀ (fun ψ => u.R Y (ζ+ψ)) φ / _ ≤ _
    simp only [fieldJet,iteratedFDeriv_comp_add_left]
    exact (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal he) _).trans
      (le_iSup (fun x => fieldJet n h₀ (u.R Y) x / ENNReal.ofReal (largeReg κ x)) (ζ+φ))
  · let a := ENNReal.ofReal ((t₀/h₀)^n)
    let v := fun Y => a * f Y
    refine le_trans (b := polymerNorm L 0 0 (fun Y => ENNReal.ofReal K₀ * (g+v) Y))
      (polymerNorm_mono_poly ?_) ?_
    · intro Y hY
      have hf' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_polymerNorm H.ho.pos le_rfl hY f).trans hf)
      have hg' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_polymerNorm H.ho.pos le_rfl hY g).trans hg)
      have ht : g Y + a*f Y ≠ ⊤ := ENNReal.add_ne_top.mpr
        ⟨hg',ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf'⟩
      obtain ⟨R,hR⟩ := H.input.regular Y hY
      have hj := H.est.taylorFluctuation 0 Y hY R
      rw [hR] at hj
      refine iSup_le fun ζ => ?_
      have hpos : 0 < fluctReg κ α₀ ζ := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
      change fieldJet n t₀ (fun ψ => u.R Y (ζ+ψ)) 0 ≤ _
      simp only [fieldJet,iteratedFDeriv_comp_add_left,add_zero]
      refine ((hj ht).2.2.1 ζ).trans_eq ?_
      rw [ENNReal.ofReal_mul hK.le,mul_right_comm]
      rfl
    rw [polymerNorm_mul]
    refine (mul_le_mul_of_nonneg_left (polymerNorm_add_le ..) zero_le).trans ?_
    unfold v
    rw [polymerNorm_mul]
    refine (mul_le_mul_of_nonneg_left (add_le_add hg (mul_le_mul
      (ENNReal.ofReal_le_ofReal H.hr) hf zero_le zero_le)) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have e : d^2 * (A*d^(3/4-η)) = A*d^(11/4-η) := by
      rw [mul_left_comm,← Real.rpow_two,← Real.rpow_add hd]; congr 2; ring
    rw [e, degree, if_pos rfl]
    linarith only [show 0 ≤ A*d^(11/4-η) by positivity]

lemma Rreg (X : Finset Blk) : Reg n (u.R X) := by
  by_cases hx : IsPoly L 0 X
  · exact H.input.regular X hx
  · rw [show u.R X = fun _ => 0 from funext (H.input.support X hx)]
    exact Reg.const _

lemma Qreg (X : Finset Blk) : Reg n (localQ (hσ := hσ) (X := X) L 0 u.g D.cov.C u.w) :=
  q_reg n H.hs H.ho.pos 0 u.g u.w D.C (fun a ha y hy => (D.shortDistance a ha y hy).1)
    D.reflection_C

lemma quad_reg (z : ℂ) (X : Finset Blk) (ζ : Field σ hσ X) : Reg n (quad D u z X ζ) := by
  have hv (b : ℝ) : Reg n (damp (hσ := hσ) (X := X) u.g u.m b) :=
    (potential_reg n (trace_bound_uniform H.hs) _ _ _).neg.exp
  have hq := (H.Qreg X).shift ζ
  exact ((Reg.const _).mul (hq.mul (hv _))).add
    ((Reg.const _).mul (hq.mul (((hv _).shift ζ).sub (hv _))))

lemma split_activity (star : Bool) (z : ℂ) :
    let h := width star L ε c d
    polymerNorm L 0 0 (fun X => Fluct.size star n h κ α₀ (activity L ε D.cov u z X)) ≤
      polymerNorm L 0 0 (fun X => Fluct.size star n h κ α₀ (quad D u z X)) +
      ENNReal.ofReal (‖z‖^3) * polymerNorm L 0 0 (fun X => Fluct.size star n h κ α₀ (liftedR u X)) := by
  intro h
  rw [← polymerNorm_mul]
  refine le_trans (polymerNorm_mono_poly ?_) (polymerNorm_add_le ..)
  intro Y _
  rw [activity_eq D,Pi.add_apply]
  exact size_add (star := star) (z := z) (F := quad D u z Y) (U := liftedR u Y)
    (fun ζ => (H.quad_reg z Y ζ).smooth) (fun ζ => ((H.Rreg Y).shift ζ).smooth) (H.widths star).1.hp

include T in
lemma numeric (hz : Fits star d η z r) :
    ENNReal.ofReal (qPrice n L K₁ A K J * powers r) +
      ENNReal.ofReal (‖z‖^3) * ENNReal.ofReal ((A+K₀*(2*A))*d^degree star η) +
      ENNReal.ofReal (pPrice n K₁ A J * powers r) ≤
      ENNReal.ofReal (inputFee n L K₁ K₀ A K J * powers r) := by
  have hr := hz.pos
  have hd := H.hd.1
  have ha := H.ha
  have hk₀ := H.h₀
  have hq := activityFee_pos n (big K₁ A) T.kp
  have hp := pFee_pos n (big K₁ A) H.ha
  have hJ := T.jp
  have hc := QEstimate.cap_pos H.ho.pos 0
  have hq' : 0 ≤ qPrice n L K₁ A K J := by unfold qPrice QEstimate.total; positivity
  have hp' : 0 ≤ pPrice n K₁ A J := by unfold pPrice; positivity
  have := powers_pos hr
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hv := hz.cube.trans (show r^3 ≤ powers r from le_add_of_nonneg_left (by positivity))
  unfold inputFee
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ A+K₀*(2*A))]

include T in
theorem input_bound (hz : Fits star d η z r) :
    inputSum star n L ε w κ α₀ D.cov u z ≤
      ENNReal.ofReal (inputFee n L K₁ K₀ A K J * powers r) := by
  unfold inputSum
  refine le_trans (add_le_add ((H.split_activity star z).trans
    (add_le_add (H.quad_bound T hz.pos hz.first)
      (mul_le_mul_of_nonneg_left (H.Rpoly star) zero_le))) ?_) (H.numeric T hz)
  exact iSup_le fun l => H.single_bound T hz.pos hz.first l.val

end Setup
end
end ConformalPhi4.BMS.Order.Interpolation
