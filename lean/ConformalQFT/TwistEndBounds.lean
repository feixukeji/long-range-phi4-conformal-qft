import ConformalQFT.TwistEndGas

/-! Pointwise comparison with the exponential of the Sobolev norm.
The error in the real part at zero source is estimated separately, before
choosing any source bound. -/
namespace ConformalQFT.Lattice.Mesh.End
open MeasureTheory Set ConformalPhi4 Flow Flow.FC Tiling BMS Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {q H : ℕ} [NeZero q] {g m c A κ δ M t b : ℝ} {U W : Volume.Activities q} {φ : Sm}

lemma guard_le (hk : 0 < κ) (q : ℕ) [NeZero q] (φ : Sm) :
    guardExp κ q φ ≤ envelope κ q φ := by
  unfold guardExp envelope
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem read_lower (q : ℕ) [NeZero q] (hk : 0 < κ) (hA : 1 ≤ A) :
    ∃ L > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) 1, ∀ {H : ℕ}, Odd H → ∀ g ∈ Ioc 0 δ, ∀ m c : ℝ,
      |m| ≤ g → |c| ≤ A → ∀ U : Volume.Activities q, size κ δ U → ∀ φ, twistedField q φ →
        1 - δ*L*envelope κ q φ ≤ (read H g m c U φ).re := by
  obtain ⟨D,hD,hu⟩ := action_bound (q := q) hk hA
  let n := (Fintype.card (Volume.Site q):ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hG := gasCost_pos q A
  refine ⟨n*D + gasCost q A,by positivity,?_⟩
  intro δ hd H hH g hg m c hm hc U hU φ hφ
  have hδ := hd.1
  have hE := envelope_pos κ q φ
  have herr := (Complex.abs_re_le_norm _).trans (read_error hH hA hg.1
    (hg.2.trans hd.2) hm hc hk hd hU hφ)
  have hp := (abs_le.mp (herr.trans (mul_le_mul_of_nonneg_left (guard_le hk q φ)
    (by positivity)))).1
  rw [Complex.sub_re] at hp
  have he : (∏ i : Volume.Site q, weight H g m c φ i).re =
      Real.exp (-(∑ i : Volume.Site q, action H g m c φ i)) := by
    simp_rw [weight_eq hH]
    rw [← Complex.ofReal_prod,Complex.ofReal_re,← Real.exp_sum,Finset.sum_neg_distrib]
  rw [he] at hp
  have ha : (∑ i : Volume.Site q, action H g m c φ i) ≤ n * (δ*D*envelope κ q φ) := by
    refine (Finset.sum_le_sum fun i _ => (hu hH g hg.1 m c hm hc φ hφ i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg.2 hD.le) hE.le)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith only [ha,hp,Real.one_sub_le_exp_neg (∑ i : Volume.Site q, action H g m c φ i)]

lemma exp_difference (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rw [abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_left (Real.one_le_exp (abs_nonneg x)) (abs_nonneg x)
    linarith [Real.add_one_le_exp x,neg_le_abs x]
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg x) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  exact (show Real.exp x - 1 ≤ x * Real.exp x by linarith).trans
    (mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr (le_abs_self _)) (Real.exp_pos _).le
      (abs_nonneg _))

def sourceCost (κ M : ℝ) := Real.exp ((M+1)^2/(4*κ))

lemma source_estimates (hk : 0 < κ) (ht : t ∈ Icc (0:ℝ) M)
    {x : ℝ} (hx : |x| ≤ t * radius q φ) :
    Real.exp x * guardExp κ q φ ^ 2 ≤ sourceCost κ M * envelope κ q φ ∧
      |Real.exp x-1| * guardExp κ q φ ≤ t * (sourceCost κ M * envelope κ q φ) := by
  let r := radius q φ
  have hr : 0 ≤ r := radius_nn _ _
  have hx' : |x| ≤ M*r := hx.trans (mul_le_mul_of_nonneg_right ht.2 hr)
  have h : (M+1)*r ≤ (M+1)^2/(4*κ) + κ*r^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (2*κ*r - (M+1))]
  have hsq := mul_nonneg hk.le (sq_nonneg r)
  constructor
  · unfold guardExp sourceCost envelope
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    change x + _ * (κ*r^2) ≤ _ + 10*κ*r^2
    push_cast
    linarith only [le_abs_self x,hx',h,hsq,hr]
  have he : |x| ≤ t * Real.exp r := hx.trans
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp r]) ht.1)
  refine (mul_le_mul_of_nonneg_right ((exp_difference x).trans
    (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc t,mul_assoc t]
  refine mul_le_mul_of_nonneg_left ?_ ht.1
  unfold sourceCost envelope
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  change r + |x| + κ*r^2 ≤ _ + 10*κ*r^2
  linarith only [hx',h,hsq]

def readCost (q : ℕ) (A κ M : ℝ) [NeZero q] :=
  (markCost q A + gasCost q A) * sourceCost κ M

lemma readCost_pos (q : ℕ) (A κ M : ℝ) [NeZero q] : 0 < readCost q A κ M :=
  mul_pos (add_pos (markCost_pos ..) (gasCost_pos ..)) (Real.exp_pos _)

theorem with_source (hH : Odd H) (hA : 1 ≤ A) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : |m| ≤ g) (hc : |c| ≤ A) (hk : 0 < κ) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hu : size κ δ U) (hb : 0 ≤ b) (hw : size κ b W) (hφ : twistedField q φ)
    (ht : t ∈ Icc (0:ℝ) M) {x : ℝ} (hx : |x| ≤ t * radius q φ) :
    ‖(Real.exp x:ℂ) * insertion H g m c U W φ‖ ≤ readCost q A κ M * b * envelope κ q φ ∧
    ‖(↑(Real.exp x-1):ℂ) * read H g m c U φ‖ ≤ readCost q A κ M * t * envelope κ q φ := by
  obtain ⟨h₁,h₂⟩ := source_estimates hk ht hx
  have hG := gasCost_pos q A
  have hW := markCost_pos q A
  have hS : 0 < sourceCost κ M := Real.exp_pos _
  have hE := envelope_pos κ q φ
  have ht' := ht.1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,norm_mul,Complex.norm_real,
    Real.norm_eq_abs]
  constructor
  · refine (mul_le_mul_of_nonneg_left (insertion_le hH hA hg hg' hm hc hk hd hu hb hw hφ)
      (Real.exp_pos x).le).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ markCost q A * b)).trans ?_
    unfold readCost
    linarith only [show 0 ≤ gasCost q A * sourceCost κ M * b * envelope κ q φ by positivity]
  refine (mul_le_mul_of_nonneg_left (read_le hH hA hg hg' hm hc hk hd hu hφ)
    (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h₂ hG.le).trans ?_
  unfold readCost
  linarith only [show 0 ≤ markCost q A * sourceCost κ M * t * envelope κ q φ by positivity]

end
end ConformalQFT.Lattice.Mesh.End
