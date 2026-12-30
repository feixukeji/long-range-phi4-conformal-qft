import ConformalPhi4.WardRemainderJet

/-! §3, Lemma 3.1. The growth rates of the two admissible complex disks. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}

def hRate (P : Plan N) (B : ℝ) := (P.CL+P.A+B) * P.A^(1/4:ℝ)
def starRate (P : Plan N) (B : ℝ) :=
  P.K₀ * ((P.CL+P.A)*P.A + P.starCost*(P.CL+P.A)) + B*P.A

set_option maxHeartbeats 650000 in
theorem Dynamics.Critical.rates (H : A.Critical g m) (he : P.A*ε ≤ 1) (k : ℕ)
    {K : Family A} (hK : (fun X => (K X).toFun) = A.bulkInput g m k)
    (w : Family A) {B : ℝ} (hB : 0 < B) :
    let a := stepCost K w P.L ε (D.center P.L ε) P.κ P.c P.K₀ B 0
    a.1 ≤ ENNReal.ofReal (hRate P B * ε^(1/4:ℝ)) ∧
    a.2 ≤ ENNReal.ofReal (starRate P B * ε) := by
  let x := D.center P.L ε
  have hx : 0 < x := A.S.pos
  have hx' : x ≤ 1 := A.S.range.2.trans he
  have hp := P.Ap
  have hcp := P.Cp
  have hq := P.kp
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hs : 0 ≤ P.starCost := by
    have := N.hi_pos
    have := P.cp
    unfold Plan.starCost; positivity
  obtain ⟨hf,hz⟩ := H.input_bounds he k
  have hf' : globalFieldNorm P.L 0 0 A.S.rg.h P.κ (A.bulkInput g m k) ≤
      ENNReal.ofReal ((P.CL+P.A)*x^(1/4:ℝ)) := by
    refine hf.trans ?_
    rw [add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx' (by norm_num)) hcp.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx' (by norm_num [ηB])) hp.le))
  have hf₀ := hf'.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
    (add_nonneg hcp.le hp.le) (Real.rpow_le_one hx.le hx' (by norm_num))))
  have hz' : globalZeroNorm P.L 0 0 A.S.rg.t (A.bulkInput g m k) ≤
      ENNReal.ofReal ((P.CL+P.A)*x) := by
    refine hz.trans ?_
    rw [add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
    have h₂ : x^(11/4-ηB) ≤ x := (Real.rpow_le_rpow_of_exponent_ge hx hx'
      (by norm_num [ηB] : (1:ℝ) ≤ 11/4-ηB)).trans_eq (Real.rpow_one _)
    exact ENNReal.ofReal_le_ofReal (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one hx.le hx' (by decide)) hcp.le)
      (mul_le_mul_of_nonneg_left h₂ hp.le))
  have hr := A.S.ratio.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num : (1:ℝ) ≤ 9/4)).trans_eq
      (Real.rpow_one _)) hs)
  simp only [stepCost,lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero,hK]
  constructor
  · refine (add_le_add hf' le_rfl).trans ?_
    change ENNReal.ofReal _ + ENNReal.ofReal (B*x^(1/4:ℝ)) ≤ _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,hRate,mul_assoc,
      ← Real.mul_rpow hp.le hε.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.le A.S.range.2 (by norm_num)) (by positivity))
  · refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hz'
      (mul_le_mul (ENNReal.ofReal_le_ofReal hr) hf₀ zero_le zero_le)) zero_le) le_rfl).trans ?_
    change _ + ENNReal.ofReal (B*x) ≤ _
    rw [← ENNReal.ofReal_mul (mul_nonneg hs hε.le),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hq.le,← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold starRate
    have hx₀ : x ≤ P.A * ε := A.S.range.2
    linarith only [mul_le_mul_of_nonneg_left hx₀ hB.le,
      mul_le_mul_of_nonneg_left hx₀ (mul_nonneg hq.le (add_nonneg hcp.le hp.le))]


/-- The same constant suffices for any rate between ε and ε^(1/4). -/
def Gate (B b CL cL es er x d : ℝ) (a : ℝ≥0∞) : Prop :=
  0 < d ∧ d ≤ 1/2 ∧ 3*(CL*x^2) ≤ 2*d*Real.log 2 ∧
  3*er ≤ 2*d*(cL*x⁻¹) ∧ 3*er ≤ 2*d*(cL*(x^2)⁻¹) ∧
  a ≤ ENNReal.ofReal (d*b/3) ∧ ENNReal.ofReal B*a ≤ ENNReal.ofReal (d*es/3)

set_option maxHeartbeats 700000 in
lemma choose_gate (P : Plan N) {B b CL cL es er : ℝ} (hB : 0 < B) (hb : 0 < b)
    (hC : 0 < CL) (hc : 0 < cL) (hs : 0 < es) (hr : 0 < er) :
    ∃ R > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ Ioc 0 (P.A*ε), ∀ v ∈ Icc ε (ε^(1/4:ℝ)),
      ∀ a ≤ ENNReal.ofReal (max (hRate P B) (starRate P B) * v),
        Gate B b CL cL es er x (R*v) a := by
  let U := max (hRate P B) (starRate P B)
  let R := max 1 (max (3*CL*P.A/(2*Real.log 2))
    (max (3*er*P.A/(2*cL)) (max (3*U/b) (3*B*U/es))))
  have hR : 0 < R := one_pos.trans_le (le_max_left _ _)
  have hm : 3*CL*P.A/(2*Real.log 2) ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn : 3*er*P.A/(2*cL) ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht : max (3*U/b) (3*B*U/es) ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA := P.Ap
  have hvac := (div_le_iff₀ (by positivity : 0 < 2*Real.log 2)).mp hm
  have hrad := (div_le_iff₀ (by positivity : 0 < 2*cL)).mp hn
  have hfl := (div_le_iff₀ hb).mp (max_le_iff.mp ht).1
  have hex := (div_le_iff₀ hs).mp (max_le_iff.mp ht).2
  refine ⟨R,hR,?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_power_le R
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/4),
    eventually_power_le P.A one_pos (by norm_num : (0:ℝ)<1)] with ε he h1 h2
  intro x hx v hv a ha
  have he₀ : 0 < ε := he
  have hv₀ := he₀.trans_le hv.1
  have hx₀ := hx.1
  have he₁ : P.A*ε ≤ 1 := by simpa using h2
  have ht₁ : x ≤ P.A*v := hx.2.trans (mul_le_mul_of_nonneg_left hv.1 hA.le)
  have ht₂ : x^2 ≤ P.A*v := (pow_le_of_le_one hx₀.le (hx.2.trans he₁) (by decide)).trans ht₁
  have hr' {t : ℝ} (h : 0 < t) (h' : t ≤ P.A*v) : 3*er ≤ 2*(R*v)*(cL*t⁻¹) := by
    rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ h]
    linarith only [mul_le_mul_of_nonneg_right hrad hv₀.le,
      mul_le_mul_of_nonneg_left h' (show 0 ≤ 3*er by positivity)]
  refine ⟨mul_pos hR hv₀,(mul_le_mul_of_nonneg_left hv.2 hR.le).trans (by simpa using h1),
    ?_,hr' hx₀ ht₁,hr' (pow_pos hx₀ 2) ht₂,ha.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hvac hv₀.le,
      mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ 3*CL by positivity)]
  · change U*v ≤ _
    linarith only [mul_le_mul_of_nonneg_right hfl hv₀.le]
  · refine (mul_le_mul_of_nonneg_left ha zero_le).trans ?_
    rw [← ENNReal.ofReal_mul hB.le]
    apply ENNReal.ofReal_le_ofReal
    change B*(U*v) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hex hv₀.le]

end
end ConformalPhi4.Flow.FC.DCutoff
