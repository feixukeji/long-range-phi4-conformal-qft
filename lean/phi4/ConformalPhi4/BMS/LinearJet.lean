import ConformalPhi4.BMS.LinearMatch
import ConformalPhi4.BMS.FluctuationTerm
import ConformalPhi4.BMS.ReadoutBound
import ConformalPhi4.BMS.QBound
import ConformalPhi4.WardEvenStability

/-! 将 (RF) 的带半径系数界用于普通幂积分。四次增长由同一细聚合物的
稳定性和 B2(ii) 吸收，零场时无此损失。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Linear
open Flow Flow.FC Tiling Classical Spatial QEstimate
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {σ n L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {h S : ℝ}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

private lemma trace_poly (T : TraceBound σ hσ X) {s : Scale V} (hs : s.q = q)
    (x : X) (i : Low) :
    Poly (volume.restrict (cb x.val)) s 1 1 (fun φ y => (fieldTrace φ x i y : ℂ)) := by
  refine Poly.linear (by rw [hs]; exact T) ?_ ?_ ?_ ?_
  · intro φ
    exact (Complex.continuous_ofReal.comp_continuousOn
      (((fieldHasTraces φ).1 x i).1.mono cb_sub_cube)).aestronglyMeasurable (cb_meas _)
  · intro φ ψ
    filter_upwards [ae_restrict_mem (cb_meas x.val)] with y hy
    simp only [Pi.add_apply,trace_sum φ ψ x i (cb_sub_cube hy),Complex.ofReal_add]
  · intro c φ
    filter_upwards [ae_restrict_mem (cb_meas x.val)] with y hy
    simp only [Pi.smul_apply,trace_scale c φ x i (cb_sub_cube hy),Complex.ofReal_mul,Complex.real_smul]
  · intro φ
    filter_upwards [ae_restrict_mem (cb_meas x.val)] with y hy
    rw [hs,Complex.norm_real,Real.norm_eq_abs]
    exact (trace_le_direction φ x i (cb_sub_cube hy)).trans
      (le_mul_of_one_le_left (apply_nonneg _ _) (one_le_two.trans s.two))

private lemma monomial {s : Scale V} {h : ℝ} (hh : 1 ≤ h)
    {x : Blk} {f : V → E3 → ℂ} {a k : ℕ}
    (hf : Poly (volume.restrict (cb x)) s a k f) (ha : a ≤ 9) (hk : k ≤ 4)
    {u : ℂ} (hu : h^k * ‖u‖ ≤ S) {t : ℝ} (ht : 1 ≤ t) (hr : s.R = h*t) :
    Jets s.q s.x s.h s.n (s.A^9 * S * t^4) (fun ψ => ∫ y in cb x, u * f ψ y) := by
  have hA := one_le_two.trans s.two
  have ht' := zero_le_one.trans ht
  have hh' := zero_le_one.trans hh
  have hu' := (mul_nonneg (pow_nonneg hh' k) (norm_nonneg u)).trans hu
  refine (hf.integrate (integrable_const u)).mono ?_
  simp only [integral_const,probReal_univ,one_smul,hr,mul_pow]
  rw [show ‖u‖ * (s.A^a * (h^k*t^k)) = s.A^a * (h^k*‖u‖) * t^k by ring]
  exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ hA ha) hu (by positivity) (by positivity))
    (pow_le_pow_right₀ ht hk) (by positivity) (by positivity)

private lemma integral_split (a : Fin 6 → ℂ) (x : X) (φ : V) :
    let v := fun y => (fieldTrace φ x (zeroIndex 2) y : ℂ)
    let j := fun i => ∫ y in cb x.val,
      a (i.castAdd 3 + 2) * (v y * (fieldTrace φ x (first i) y : ℂ))
    (∫ y in cb x.val, cell a x φ y) =
      (∫ y in cb x.val, a 0 * v y ^ 4) + (∫ y in cb x.val, a 1 * v y ^ 2) +
        (j 0 + j 1 + j 2) + a 5 := by
  intro v j
  let w (i : Fin 3) y := a (i.castAdd 3 + 2) * (v y * (fieldTrace φ x (first i) y : ℂ))
  have ht (i) := ((fieldHasTraces φ).1 x i).1
  have hv : ContinuousOn v (cube x.val.pos) := Complex.continuous_ofReal.comp_continuousOn (ht _)
  have hi (k : ℕ) (b : ℂ) : IntegrableOn (fun y => b * v y ^ k) (cb x.val) :=
    ((continuousOn_const.mul (hv.pow k)).integrableOn_compact (cube_compact _)).mono_set cb_sub_cube
  have hj (i) : IntegrableOn (w i) (cb x.val) :=
    ((continuousOn_const.mul (hv.mul (Complex.continuous_ofReal.comp_continuousOn (ht _)))).integrableOn_compact
      (cube_compact _)).mono_set cb_sub_cube
  have h₁ := (hi 4 (a 0)).add (hi 2 (a 1))
  have h₂ := ((hj 0).add (hj 1)).add (hj 2)
  have he : cell a x φ = ((fun y => a 0 * v y ^ 4) + (fun y => a 1 * v y ^ 2)) +
      (w 0 + w 1 + w 2) + fun _ => a 5 := by
    funext y
    simp only [cell,extractionPolynomial,Fin.sum_univ_three,Pi.add_apply,w,v,mul_assoc]
  rw [he,integral_add' (h₁.add h₂) (integrable_const _),integral_add' h₁ h₂,
    integral_add' (hi 4 _) (hi 2 _),integral_add' ((hj 0).add (hj 1)) (hj 2),
    integral_add' (hj 0) (hj 1)]
  simp only [integral_const,probReal_univ,one_smul]
  rfl

def Coeff (h S : ℝ) (a : Fin 6 → ℂ) : Prop :=
  h^4*‖a 0‖ ≤ S ∧ h^2*‖a 1‖ ≤ S ∧ ‖a 5‖ ≤ S ∧
    ∀ i : Fin 3, h^2*‖a (i.castAdd 3 + 2)‖ ≤ S

def price (n : ℕ) := (n+1:ℝ) * (6 * (2+2^n)^9) * 8
lemma price_pos (n : ℕ) : 0 < price n := by unfold price; positivity

private lemma cell_bound (n : ℕ) (T : TraceBound σ hσ X) (hh : 1 ≤ h)
    {a : Fin 6 → ℂ} (ha : Coeff h S a) (φ : V) (x : X) :
    Jets q φ h n (6 * ((2+2^n)^9 * S * (q φ / h + 1)^4))
      (fun ψ => ∫ y in cb x.val, cell a x ψ y) := by
  let t := q φ / h + 1
  have hh' := zero_lt_one.trans_le hh
  have hq := apply_nonneg q φ
  have ht : 1 ≤ t := le_add_of_nonneg_left (by positivity)
  have he : h*t = q φ + h := by unfold t; field_simp
  let s : Scale V := ⟨q,φ,h,n,2+2^n,h*t,le_add_of_nonneg_right (by positivity),
    le_add_of_nonneg_left zero_le_two,one_le_mul_of_one_le_of_one_le hh ht,
    by rw [he]; linarith,by rw [he]; linarith⟩
  have hu := trace_poly T (s := s) rfl x (zeroIndex 2)
  have h₄ := monomial hh (hu.pow 4) (by decide) (by decide) ha.1 ht rfl
  have h₂ := monomial hh (hu.pow 2) (by decide) (by decide) ha.2.1 ht rfl
  have hm (i : Fin 3) := monomial hh (hu.mul (trace_poly T rfl x (first i)))
    (by decide) (by decide) (ha.2.2.2 i) ht rfl
  have hS := (norm_nonneg _).trans ha.2.2.1
  have h₀ : Jets s.q s.x s.h s.n (s.A^9*S*t^4) (fun _ => a 5) :=
    Jets.const _ (ha.2.2.1.trans ((le_mul_of_one_le_left hS (one_le_pow₀ (one_le_two.trans s.two))).trans
      (le_mul_of_one_le_right (by have := s.two; positivity) (one_le_pow₀ ht))))
  simp_rw [integral_split]
  refine (((h₄.add h₂).add (((hm 0).add (hm 1)).add (hm 2))).add h₀).mono ?_
  change _ ≤ 6*(s.A^9*S*t^4)
  exact le_of_eq (by ring)

theorem poly_jet (n : ℕ) (T : TraceBound σ hσ X) (h8 : X.card ≤ 8) (hh : 1 ≤ h)
    {a : Fin 6 → ℂ} (ha : Coeff h S a) (φ : V) :
    ContDiff ℝ n (poly (hσ := hσ) (X := X) a) ∧
    fieldJet n h (poly a) φ ≤ ENNReal.ofReal (price n * S * (q φ / h + 1)^4) := by
  have hb := cell_bound n T hh ha φ
  have hf (x : X) (_ : x ∈ univ) := (hb x).smooth
  refine ⟨ContDiff.sum hf,(Fluct.jet_sum univ _ hf h φ).trans ?_⟩
  refine (sum_le_sum fun x _ => QEstimate.jet_le (zero_le_one.trans hh) (hb x)).trans ?_
  rw [sum_const,card_univ,Fintype.card_coe,← ENNReal.ofReal_nsmul,nsmul_eq_mul]
  have h₀ : (X.card:ℝ) ≤ 8 := by exact_mod_cast h8
  have hS := (norm_nonneg _).trans ha.2.2.1
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h₀ (by positivity)).trans_eq
    (by unfold price; ring))

lemma jet_sub {f g : V → ℂ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (h : ℝ) (φ : V) :
    fieldJet n h (fun ψ => f ψ - g ψ) φ ≤ fieldJet n h f φ + fieldJet n h g φ := by
  unfold fieldJet
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← mul_add,fun_iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hj')).contDiffAt
    (hg.of_le (by exact_mod_cast hj')).contDiffAt]
  refine mul_le_mul_of_nonneg_left (iSup_le fun v => ?_) zero_le
  rw [sub_apply]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (sharp_eval_le _ _ (fun i => (v i).property))
    (sharp_eval_le _ _ (fun i => (v i).property))

end
end ConformalPhi4.BMS.Order.Linear
