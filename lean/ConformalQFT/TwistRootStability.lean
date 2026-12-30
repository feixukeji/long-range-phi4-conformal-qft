import ConformalQFT.TwistRootDomain

/-! The simultaneous disk on the actual, unmarked mesh path. At path
parameter one both terms of the stability cost are bounded by `x²`.
The admissible radius is thus proportional to `x⁻¹`. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open BMS.Order.Stability BMS.Order.Interpolation
open scoped ENNReal SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option Elab.async false
attribute [local irreducible] BMS.Order.Readout.count rcount Dg System.run Shell.covariance
  Shell.fluctuation FSp.clos

variable {A T κ x r : ℝ} {S : System} {g m : ℝ} {k : ℕ}

lemma amount_one (hx : x ∈ Ioc (0:ℝ) 1) : amount x ηB 1 ≤ 2*x^2 := by
  have h : x^(11/4-ηB) ≤ x^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by norm_num [ηB])
  simp only [amount,norm_one,one_pow,one_mul]
  linarith

lemma stable_at_one (hA : 1 ≤ A) (hT : 0 < T) {J : ℝ} (hJ : 0 < J)
    (hSob : Sob 6 (by decide) J) (hk : 0 < S.κ)
    (h : scales S g k A) (hu : inStage S g m k A)
    (hc : ∀ j, CovBound (depth S j) A (C S j))
    (ha : ∀ X, IsPoly S.L 0 X → X.card ≤ 8 → ∀ i,
      ‖readout S g m k X i‖ ≤ T*(S.stage g k).x^(11/4-ηB))
    (hr : 0 < r) (hr' : 2*r ≤ margin 10 S.L A T J S.κ)
    (hv : 2*vacuumCost S.L A T*(S.stage g k).x ≤ Real.log 2) :
    let s := S.stage g k
    Counterterm.Stable (hσ := (by decide : 2 ≤ 6)) 10 (depth S k*S.L) S.L false
      s.h S.κ (r*s.x⁻¹) (coupling S g m k) (scaledMass S g m k)
      (C S (k+1) 0) (counter S g m k) ∧
      ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm S.L l, localZero S g m k W l‖ ≤ Real.log 2 := by
  intro s
  have hx : 0 < s.x := h.dp
  have hx₁ := h.2.2.1
  have hA' := zero_lt_one.trans_le hA
  have hdim : d S = scalingDimension S.ε := Contour.dimension _
  have hC (j) (z) : |Shell.covariance S.F (power S.ε) (scalingDimension S.ε) S.L j z| ≤ A := by
    rw [← hdim]
    exact (hc j z).1
  obtain ⟨hg,hg',hm⟩ := h.scaled S.odd.pos hu.1
  have hL : (1:ℝ) ≤ S.L := by exact_mod_cast S.odd.pos
  have hs : s.x ≤ cap 10 A ^ 4 :=
    (le_mul_of_one_le_right hx.le (one_le_pow₀ hL)).trans h.2.2.2.2.2.1
  have hh : s.x*s.h^4 ≤ cap 10 A ^ 4 :=
    (BMS.Order.radius_fourth hx S.c).trans_le (pow_le_pow_left₀ h.cp.le h.2.2.2.2.1 4)
  have hb : r*s.x⁻¹ * amount s.x ηB 1 ≤ margin 10 S.L A T J S.κ * s.x := by
    refine (mul_le_mul_of_nonneg_left (amount_one hx₁) (by positivity : 0 ≤ r*s.x⁻¹)).trans ?_
    rw [show r*s.x⁻¹*(2*s.x^2) = 2*r*s.x by field_simp]
    exact mul_le_mul_of_nonneg_right hr' hx.le
  constructor
  · have hd := Contour.stable_disk (F := S.F) (star := false) (by decide : 4 ≤ 6)
      hJ.le hSob S.odd h.1 k hA' (hC k) (hC (k+1)) hT hk hx₁ hs h.hp hh hg hg' hm ha
      (by positivity : 0 ≤ r*s.x⁻¹) (Or.inl hb)
    simp only [one_pow,one_mul] at hd
    unfold counter meshExtract scaledMass coupling C
    rw [hdim]
    exact hd
  intro l _
  have hv' := Contour.vacuum_bound (F := S.F) h.1 S.odd k hA' hT hx (hC k) (hC (k+1))
    hg' ha 1 l
  simp only [Step.vacuum_one] at hv'
  have he := vacuumCost_pos S.L hA' hT
  unfold localZero C coupling
  rw [hdim]
  refine hv'.trans ((mul_le_mul_of_nonneg_left (amount_one hx₁) he.le).trans ?_)
  have hsq : s.x^2 ≤ s.x := pow_le_of_le_one hx.le hx₁.2 (by decide)
  exact le_trans (le_of_eq (by ring : vacuumCost S.L A T * (2*s.x^2) =
    2*vacuumCost S.L A T*s.x^2)) ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans hv)

lemma stability_uniform (hA : 1 ≤ A) (hT : 0 < T) (hk : 0 < κ) (L : ℕ) :
    ∃ r > (0:ℝ), ∃ x₀ > (0:ℝ), ∀ S : System, S.L = L → S.κ = κ →
    (∀ j, CovBound (depth S j) A (C S j)) → ∀ g m k,
    scales S g k A → inStage S g m k A → (S.stage g k).x ≤ x₀ →
    (∀ X, IsPoly S.L 0 X → X.card ≤ 8 → ∀ i,
      ‖readout S g m k X i‖ ≤ T*(S.stage g k).x^(11/4-ηB)) →
    let s := S.stage g k
    Counterterm.Stable (hσ := (by decide : 2 ≤ 6)) 10 (depth S k*S.L) S.L false
      s.h S.κ (r*s.x⁻¹) (coupling S g m k) (scaledMass S g m k)
      (C S (k+1) 0) (counter S g m k) ∧
      ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm S.L l, localZero S g m k W l‖ ≤ Real.log 2 := by
  obtain ⟨J,hJ,hSob⟩ := sob_exists (by decide : 4 ≤ 6)
  have hA' := zero_lt_one.trans_le hA
  have hR := margin_pos hA' hT hJ.le hk 10 L
  have hV := vacuumCost_pos L hA' hT
  have hlog := Real.log_pos one_lt_two
  refine ⟨margin 10 L A T J κ / 2,half_pos hR,Real.log 2 / (2*vacuumCost L A T),by positivity,?_⟩
  intro S hl hκ hc g m k h hu hx ha
  subst L κ
  exact stable_at_one hA hT hJ hSob hk h hu hc ha (half_pos hR) (by rw [mul_div_cancel₀ _ two_ne_zero])
    ((le_div_iff₀' (by positivity)).mp hx)

end
end ConformalQFT.Lattice.Mesh.Quotient
