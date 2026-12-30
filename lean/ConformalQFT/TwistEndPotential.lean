import ConformalQFT.TwistEndData

/-! Real terminal weights. Their upper bound uses stability on each
sample. The lower bound on the empty family retains the factor `g`. -/
namespace ConformalQFT.Lattice.Mesh.End
open MeasureTheory Set ConformalPhi4 Flow Flow.FC Tiling BMS Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
variable {q H : ℕ} {g m c A κ : ℝ}

def action (H : ℕ) (g m c : ℝ) (φ : Sm) (i : Volume.Site q) :=
  (∑ z ∈ sites H (Volume.rep i),
    (g * wick4 c (DCutoff.eval φ (point H z)) + m * wick2 c (DCutoff.eval φ (point H z)))) /
    (H:ℝ)^3

lemma weight_eq (hH : Odd H) (g m c : ℝ) (φ : Sm) (i : Volume.Site q) :
    weight H g m c φ i = ↑(Real.exp (-action H g m c φ i)) := by
  have hl : ∀ x ∈ ({Volume.block 0 (Volume.rep i)} : Finset Blk), x.lev = 0 :=
    fun x hx => by rw [Finset.mem_singleton.mp hx]; rfl
  rw [weight,meshPotential_smoothField hH hl,region,Finset.singleton_biUnion]
  simp only [action,onsite,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
  rfl

lemma weight_meas (hH : Odd H) (g m c : ℝ) (i : Volume.Site q) :
    Measurable (fun φ => weight H g m c φ i) := by
  simp_rw [weight_eq hH]
  refine Complex.continuous_ofReal.measurable.comp (Measurable.exp (Measurable.neg ?_))
  have ht : Continuous (fun x => g * wick4 c x + m * wick2 c x) := by
    unfold wick4 wick2
    fun_prop
  unfold action
  exact (Finset.measurable_fun_sum _ fun z _ =>
    ht.measurable.comp (ev_meas_at (point H z).ofLp)).div_const _

def cost (A : ℝ) := (1+6*A)^2/4 + 3*A^2 + A

lemma cost_nn (hA : 1 ≤ A) : 0 ≤ cost A := by
  have := zero_le_one.trans hA
  unfold cost
  positivity

lemma onsite_lo (hA : 1 ≤ A) (hg : 0 < g) (hm : |m| ≤ g) (hc : |c| ≤ A) (t : ℝ) :
    -(g*cost A) ≤ g * wick4 c t + m * wick2 c t := by
  have hA' := zero_le_one.trans hA
  have hsq : c^2 ≤ A^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
  refine le_trans (neg_le_neg ?_) (CutMeas.pot_lo hg m c t)
  calc
    _ ≤ (g + 6*g*A)^2 / (4*g) + 3*g*A^2 + g*A := by gcongr
    _ = _ := by unfold cost; field_simp

lemma weight_bound (hH : Odd H) (hA : 1 ≤ A) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : |m| ≤ g) (hc : |c| ≤ A) (φ : Sm) (i : Volume.Site q) :
    ‖weight H g m c φ i‖ ≤ Real.exp (cost A) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  rw [weight_eq hH,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,Real.exp_le_exp,
    neg_le,action,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Finset.sum_le_sum fun z (_ : z ∈ sites H (Volume.rep i)) =>
    onsite_lo hA hg hm hc (DCutoff.eval φ (point H z)))
  rw [Finset.sum_const,Mesh.volume hH,nsmul_eq_mul,Nat.cast_pow,mul_comm (-cost A)]
  exact mul_le_mul_of_nonneg_left (neg_le_neg (mul_le_of_le_one_left (cost_nn hA) hg')) (by positivity)

def price (A T : ℝ) := T^2 + (6*A+1)*T + 3*A^2 + A

lemma price_nn (hA : 1 ≤ A) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ price A T := by
  have := zero_le_one.trans hA
  unfold price
  positivity

lemma onsite_hi (hA : 1 ≤ A) (hg : 0 < g) (hm : |m| ≤ g) (hc : |c| ≤ A)
    {t T E : ℝ} (hT : 0 ≤ T) (hE : 1 ≤ E) (ht : t^2 ≤ T*E) :
    g * wick4 c t + m * wick2 c t ≤ g * price A T * E^2 := by
  have ha := zero_le_one.trans hA
  have he := zero_le_one.trans hE
  have he' : 1 ≤ E^2 := one_le_pow₀ hE
  have h₂ : t^2 ≤ T*E^2 := ht.trans (mul_le_mul_of_nonneg_left (by nlinarith) hT)
  have h₄ : t^4 ≤ T^2 * E^2 := by
    rw [← mul_pow,show (4:ℕ) = 2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) ht _
  have h₁ : m * wick2 c t ≤ g * (t^2 + A) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,wick2]
    exact mul_le_mul hm ((abs_sub ..).trans (by rwa [abs_of_nonneg (sq_nonneg _),
      add_le_add_iff_left])) (abs_nonneg _) hg.le
  have hw : wick4 c t ≤ t^4 + 6*A*t^2 + 3*A^2 := by
    have hsq : c^2 ≤ A^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
    have hn := mul_le_mul_of_nonneg_right (abs_le.mp hc).1 (sq_nonneg t)
    unfold wick4
    linarith
  refine (add_le_add (mul_le_mul_of_nonneg_left hw hg.le) h₁).trans ?_
  rw [← mul_add,mul_assoc g (price A T)]
  apply mul_le_mul_of_nonneg_left _ hg.le
  unfold price
  linarith only [h₄,h₂,mul_le_mul_of_nonneg_left h₂ ha,
    mul_le_mul_of_nonneg_left he' ha,mul_le_mul_of_nonneg_left he' (sq_nonneg A)]

variable [NeZero q]

def envelope (κ : ℝ) (q : ℕ) [NeZero q] (φ : Sm) := Real.exp (10*κ*radius q φ^2)

lemma envelope_pos (κ : ℝ) (q : ℕ) [NeZero q] (φ : Sm) : 0 < envelope κ q φ := Real.exp_pos _

lemma action_bound (hk : 0 < κ) (hA : 1 ≤ A) :
    ∃ L > (0:ℝ), ∀ {H : ℕ}, Odd H → ∀ g > (0:ℝ), ∀ m c : ℝ, |m| ≤ g → |c| ≤ A →
      ∀ φ, twistedField q φ → ∀ i : Volume.Site q, action H g m c φ i ≤ g*L*envelope κ q φ := by
  obtain ⟨D,hD,hd⟩ := source_bound (q := q)
  let T := D^2/κ
  have hT : 0 ≤ T := by unfold T; positivity
  have hP := price_nn hA hT
  refine ⟨price A T + 1,by positivity,fun {H} hH g hg m c hm hc φ hφ i => ?_⟩
  let r := radius q φ
  let E := Real.exp (κ*r^2)
  have he : 1 ≤ E := Real.one_le_exp (by positivity)
  have ht (x : R3) : (DCutoff.eval φ x)^2 ≤ T*E := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hd φ hφ x) 2
    rw [sq_abs,mul_pow] at h
    refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (show κ*r^2 ≤ E by unfold E; linarith [Real.add_one_le_exp (κ*r^2)]) hT))
    change D^2*r^2 = D^2/κ*(κ*r^2)
    field_simp
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH.pos
  rw [action,div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun z _ => onsite_hi hA hg hm hc hT he (ht (point H z))).trans ?_
  rw [Finset.sum_const,Mesh.volume hH,nsmul_eq_mul,Nat.cast_pow,mul_comm ((H:ℝ)^3)]
  have he' : E^2 ≤ envelope κ q φ := by
    rw [show E = _ from rfl,← Real.exp_nat_mul,envelope,Real.exp_le_exp]
    change _ ≤ 10*κ*r^2
    push_cast
    linarith [mul_nonneg hk.le (sq_nonneg r)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hg.le) he' (sq_nonneg _) (by positivity)) (by positivity)

end
end ConformalQFT.Lattice.Mesh.End
