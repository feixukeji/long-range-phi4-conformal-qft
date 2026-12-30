import ConformalPhi4.WardSegmentJet
import ConformalPhi4.WardSourceJet

/-! Zero-field control after translation by a direction bounded
independently of the activity radius. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ContDiff
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Seminorm ℝ E}
  {f : E → ℂ} {x : E} {a b R : ℝ} {j : ℕ}

theorem sharp_chain (hf : ContDiff ℝ 9 f) (hR : 0 < R) (hx : p x ≤ R) (hb : 0 ≤ b)
    (h₀ : ∀ j ≤ 9, sharp p (iteratedFDeriv ℝ j f 0) ≤ ENNReal.ofReal b)
    (h₁ : ∀ t ∈ Set.Icc (0:ℝ) 1,
      sharp p (iteratedFDeriv ℝ 9 f (t • x)) ≤ ENNReal.ofReal b)
    {j : ℕ} (hj : j ≤ 9) : sharp p (iteratedFDeriv ℝ j f x) ≤ ENNReal.ofReal ((1+R)^9*b) := by
  have h (n : ℕ) : ∀ i, i+n=9 → ∀ t ∈ Set.Icc (0:ℝ) 1,
      sharp p (iteratedFDeriv ℝ i f (t • x)) ≤ ENNReal.ofReal ((1+R)^n*b) := by
    induction n with
    | zero =>
      intro i hi t ht
      rw [Nat.add_zero] at hi
      rw [hi,pow_zero,one_mul]
      exact h₁ _ ht
    | succ n ih =>
      intro i hi t ht
      refine (sharp_segment hf (show i < 9 by omega) hR hx hb (by positivity)
        (h₀ i (by omega)) (ih (i+1) (by omega)) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      have h₂ := le_mul_of_one_le_left hb (one_le_pow₀ (le_add_of_nonneg_right hR.le) (n := n))
      rw [pow_succ' (1+R)]
      linarith only [h₂]
  have H := h (9-j) j (by omega) 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [one_smul] at H
  exact H.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right hR.le) (by omega)) hb))

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {t h κ : ℝ}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

lemma reg_smul_le (hk : 0 ≤ κ) (v : V) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    largeReg κ (a • v) ≤ largeReg κ v := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hk
  have h₁ := gradient_convex.2 (show v ∈ Set.univ from trivial)
    (show (0:V) ∈ Set.univ from trivial) ha.1 (sub_nonneg.mpr ha.2) (by ring : a+(1-a)=1)
  have h₀ : gradientEnergy (0:V) = 0 := by
    have hz (x : X) (i : {i // i ∈ mi σ}) : (((0:V).val.ofLp x).ofLp i) = 0 := rfl
    simp [gradientEnergy,hz]
  simp only [smul_zero,add_zero,h₀,smul_eq_mul,mul_zero] at h₁
  exact h₁.trans (mul_le_of_le_one_left
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity) ha.2)

def translationPrice (t R : ℝ) := 10 * t^9 * ((1+R)^9 * (Nat.factorial 9:ℝ))

lemma zero_scale (ht : 1 ≤ t) (hj : j ≤ 9) : (t^j / (j.factorial:ℝ))⁻¹ ≤ (Nat.factorial 9:ℝ) := by
  rw [inv_div]
  exact (div_le_self (by positivity) (one_le_pow₀ ht)).trans (Nat.cast_le.mpr (Nat.factorial_le hj))

theorem translated_jet (K : Activity σ hσ X) (ht : 1 ≤ t) (hh : 0 < h) (hk : 0 ≤ κ)
    (hR : 0 < R) {v : V} (hv : q v ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₀ : zeroFieldNorm t K ≤ ENNReal.ofReal a)
    (h₁ : fieldNorm h κ K ≤ ENNReal.ofReal b) :
    fieldJet t K v ≤ ENNReal.ofReal (translationPrice t R *
      (a + (t/h)^9 * (b * largeReg κ v))) := by
  have ht' := zero_lt_one.trans_le ht
  let D := (t/h)^9 * (b * largeReg κ v)
  have hr : 0 < largeReg κ v := Real.exp_pos _
  have hD : 0 ≤ D := by unfold D; positivity
  let c := (Nat.factorial 9:ℝ) * (a+D)
  have hc : 0 ≤ c := by unfold c; positivity
  have hlow (j : ℕ) (hj : j ≤ 9) : sharp q (iteratedFDeriv ℝ j K 0) ≤ ENNReal.ofReal c :=
    (sharp_le_of_fieldJet ht' h₀ hj).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (zero_scale ht hj) (le_add_of_nonneg_right hD) ha (by positivity)))
  have htop (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      sharp q (iteratedFDeriv ℝ 9 K (u • v)) ≤ ENNReal.ofReal c := by
    have he : fieldJet h K (u • v) ≤ ENNReal.ofReal (b*largeReg κ v) := by
      rw [ENNReal.ofReal_mul hb]
      exact (fieldJet_le_fieldNorm_mul _ _ _ _).trans
        (mul_le_mul h₁ (ENNReal.ofReal_le_ofReal (reg_smul_le hk v u hu)) zero_le zero_le)
    refine (sharp_le_of_fieldJet hh he le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha)
      (show 0 ≤ (Nat.factorial 9:ℝ) by positivity))
    unfold D
    rw [inv_div,div_pow]
    have hpow := one_le_pow₀ ht (n := 9)
    calc
      _ = (Nat.factorial 9:ℝ) * (1/h^9*(b*largeReg κ v)) := by ring
      _ ≤ _ := by gcongr
  unfold fieldJet activityJet
  have ht₉ := pow_pos ht' 9
  refine (sum_le_sum (g := fun _ => ENNReal.ofReal (t^9*((1+R)^9*c))) fun j hj => ?_).trans_eq ?_
  · have hj' : j ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [ENNReal.ofReal_mul ht₉.le]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal
      ((div_le_self (by positivity) (by exact_mod_cast j.factorial_pos : (1:ℝ) ≤ j.factorial)).trans
        (pow_le_pow_right₀ ht hj'))) (sharp_chain K.smooth hR hv hc hlow htop hj') zero_le zero_le
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold translationPrice c D
  rw [show (10:ℝ)*t^9*((1+R)^9*(Nat.factorial 9:ℝ)) *
      (a+(t/h)^9*(b*largeReg κ v)) = 10*(t^9*((1+R)^9*((Nat.factorial 9:ℝ) *
      (a+(t/h)^9*(b*largeReg κ v))))) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10)]
  norm_num

end
end ConformalPhi4.BMS
