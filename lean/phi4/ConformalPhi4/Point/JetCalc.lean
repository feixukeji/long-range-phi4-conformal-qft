import ConformalPhi4.Point.DoubleRead

/-! 只在零场取九阶喷射。余项消去乘上的七次背景权时，
利用大半径喷射有界且零阶接近一。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Projection Classical
set_option maxHeartbeats 1700000
variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X
variable {f g : Field σ hσ X → ℂ} {h t a b e : ℝ}

/-- 带实数上界的正则零场喷射。 -/
structure AtZero (t a : ℝ) (f : V → ℂ) : Prop where
  nn : 0 ≤ a
  reg : Regular f
  bound : zeroFieldNorm t f ≤ ENNReal.ofReal a

namespace AtZero

lemma const (t : ℝ) (z : ℂ) : AtZero (X := X) (hσ := hσ) t ‖z‖ (fun _ => z) :=
  ⟨norm_nonneg _,Regular.const _,fieldJet_const_le 0 t z⟩

lemma mono (hf : AtZero t a f) (ha : a ≤ b) : AtZero t b f :=
  ⟨hf.nn.trans ha,hf.reg,hf.bound.trans (ENNReal.ofReal_le_ofReal ha)⟩

lemma add (hf : AtZero t a f) (hg : AtZero t b g) :
    AtZero t (a+b) (f+g) := by
  have hf' : JetBound t 0 f (ENNReal.ofReal a) := ⟨hf.reg,hf.bound⟩
  have hg' : JetBound t 0 g (ENNReal.ofReal b) := ⟨hg.reg,hg.bound⟩
  refine ⟨add_nonneg hf.nn hg.nn,hf.reg.add hg.reg,?_⟩
  rw [ENNReal.ofReal_add hf.nn hg.nn]
  exact (hf'.add hg').2

lemma sub (hf : AtZero t a f) (hg : AtZero t b g) :
    AtZero t (a+b) (f-g) := by
  refine ⟨add_nonneg hf.nn hg.nn,hf.reg.sub hg.reg,?_⟩
  rw [ENNReal.ofReal_add hf.nn hg.nn]
  exact (Joint.jet_sub hf.reg hg.reg t 0).trans (add_le_add hf.bound hg.bound)

lemma mul (hf : AtZero t a f) (hg : AtZero t b g) (ht : 0 ≤ t) :
    AtZero t (a*b) (f*g) := by
  refine ⟨mul_nonneg hf.nn hg.nn,hf.reg.mul hg.reg,?_⟩
  rw [ENNReal.ofReal_mul hf.nn]
  exact (fieldJet_mul_le hf.reg hg.reg ht 0).trans (mul_le_mul hf.bound hg.bound zero_le zero_le)

lemma smul (hf : AtZero t a f) (z : ℝ) (ht : 0 ≤ t) : AtZero t (|z| * a) (z • f) := by
  have h := (const (X := X) (hσ := hσ) t z).mul hf ht
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  rw [show z • f = (fun _ => (z:ℂ)) * f by ext; simp [Complex.real_smul]]
  exact h

lemma pow (hf : AtZero t a f) (n : ℕ) (ht : 0 ≤ t) : AtZero t (a^n) (f^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    simpa only [norm_one] using! const (X := X) (hσ := hσ) t 1
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul hf ht

lemma smaller (hf : AtZero h a f) (ht : 0 ≤ t) (hth : t ≤ h) : AtZero t a f := by
  refine ⟨hf.nn,hf.reg,le_trans ?_ hf.bound⟩
  unfold zeroFieldNorm fieldJet activityJet
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hth j) (Nat.cast_nonneg j.factorial))) zero_le

lemma lower_radius (hf : AtZero h a f) (ht : 0 ≤ t) (hh : 0 < h) (hth : t ≤ h)
    (hz : f 0 = 0) : AtZero t (t/h*a) f := by
  have hr := div_nonneg ht hh.le
  refine ⟨mul_nonneg hr hf.nn,hf.reg,?_⟩
  rw [ENNReal.ofReal_mul hr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf.bound zero_le)
  unfold zeroFieldNorm fieldJet activityJet
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = 0
  · subst j; simp only [sharp_zero_exact,hz,norm_zero,ENNReal.ofReal_zero,mul_zero,le_refl]
  rw [← mul_assoc,← ENNReal.ofReal_mul hr]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he := mul_le_mul_of_nonneg_right (pow_le_of_le_one hr ((div_le_one hh).mpr hth)
    (by omega : j ≠ 0)) (pow_nonneg hh.le j)
  rwa [div_pow,div_mul_cancel₀ _ (pow_ne_zero j hh.ne')] at he

lemma near_one (hf : AtZero h a f) (ht : 0 ≤ t) (hh : 0 < h) (hth : t ≤ h)
    (hz : ‖f 0 - 1‖ ≤ 1/4) (hs : (t/h)*(a+2) ≤ 1/4) : AtZero t (1/2) (f-1) := by
  have h₀ : ‖f 0‖ ≤ 2 := by
    have h := norm_le_norm_sub_add (f 0) 1
    rw [norm_one] at h
    linarith
  have h₁ := (hf.sub ((const h (f 0)).mono h₀)).lower_radius ht hh hth (by simp)
  have h₂ := (h₁.mono hs).add ((const t (f 0 - 1)).mono hz)
  rw [show f - (fun _ => f 0) + (fun _ => f 0 - 1) = f-1 by funext x; simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply]; ring] at h₂
  exact h₂.mono (by norm_num)

lemma cancel (ht : 0 ≤ t) (hf : AtZero t (1/2) (f-1))
    (hg : AtZero t b g) (hp : AtZero t a (f*g)) : AtZero t (2*a) g := by
  let x := (zeroFieldNorm t g).toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hl : AtZero t x g :=
    ⟨hx,hg.reg,(ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg.bound)).symm.le⟩
  have h := hp.sub (hf.mul hl ht)
  rw [show f*g - (f-1)*g = g by ring] at h
  exact hl.mono (by linarith only [show x ≤ a + 1/2*x from
    (ENNReal.toReal_le_of_le_ofReal h.nn h.bound)])

end AtZero
end
end ConformalPhi4.BMS
