import ConformalPhi4.WardPostStar

/-! Source increments cost one power of the extraction error, even
if the increment itself lies outside the small ball. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Extraction Classical
set_option maxHeartbeats 1500000
variable {σ L : ℕ} {hσ : 2 ≤ σ} {ho : Odd L} {y : Blk} {X Z : Finset Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η δ : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w J : ∀ X, Activity σ hσ X}
variable (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ ho e gbar p η D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hK₀ : 0 < K₀)
  (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A κ c e gbar δ η u)
  (hc : InCouplingRange A gbar (1/6) u.g u.m) (hCL : 0 < CL) (hes : 0 < es) (her : 0 < er)
  {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hv : 3*(CL*gbar^2) ≤ 2*d*Real.log 2)
  (hR : 3*er ≤ 2*d*(cL*(gbar^2)⁻¹))

variable (hK : SupportedOnPolymers L 1 (fun X => K X))
  {V : RemainderData σ hσ} (hv₁ : SupportedOnPolymers L 1 V) (hy : At y V)
  (hr : ∀ X, Regular (V X))

include H S hk ha hK₀ hδ hδ' hu hc hCL hes her hd hd' hv hR hK hv₁ hy hr in
theorem send_error :
    let t := referenceRadius L e
    let Q (F : RemainderData σ hσ) := globalZeroNorm L 1 (p+4) t F
    let q := ENNReal.ofReal (16 * StepLine.extractPrice K₀ CL es er * d)
    Q (fun X => K X) ≤ ENNReal.ofReal (es/2) → Q V ≠ ⊤ →
      globalZeroNorm L 1 p t (send L e D.cov M.P u K V - V) ≤ q * Q V := by
  intro t Q q hb hf
  choose U hU using hr
  have hUs : SupportedOnPolymers L 1 (fun X => U X) := by
    rw [show (fun X => (U X).toFun) = V from funext hU]; exact hv₁
  have hs (z) : SupportedOnPolymers L 1 (fun X => perturb K U z X) := by
    intro X hx φ
    change K X φ + z * U X φ = 0
    rw [show K X φ = 0 from hK X hx _,show U X φ = 0 from hUs X hx _,mul_zero,add_zero]
  let R (z : ℂ) := push L e D.cov M.P u K V z - fun X => (perturb K U z X).toFun
  have hJ (z X) : Regular (R z X) :=
    (push_regular (K := K) (u := u) H hk ha (fun X => ⟨U X,hU X⟩) ho z X).sub ⟨perturb K U z X,rfl⟩
  have he (z X φ) : R z X φ - R 0 X φ = z * (R 1 X φ - R 0 X φ) := by
    have ht := push_eq (K := K) (u := u) (ho := ho) (M := M) hy z X φ
    dsimp only at ht
    simp only [R,Pi.sub_apply,perturb,Activity.add,Activity.smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination ht
  have he' : R 1 - R 0 = send L e D.cov M.P u K V - V := by
    funext X φ
    simp only [R,send,Pi.sub_apply,perturb,Activity.add,Activity.smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,hU]; ring
  let b := 4 * StepLine.extractPrice K₀ CL es er * d
  have hp : 0 < b := by unfold b StepLine.extractPrice; positivity
  have hc' (z : ℂ) (hz : ENNReal.ofReal ‖z‖ * Q V ≤ ENNReal.ofReal (es/2)) :
      globalCost L 1 p t none (R z) ≤ ENNReal.ofReal (b*es) := by
    have hh : Q (fun X => perturb K U z X) ≤ ENNReal.ofReal es := by
      rw [← show (fun X => (U X).toFun) = V from funext hU] at hz
      exact (perturb_le K U L 1 (p+4) 0 0 t z).2.trans (add_halves_le hes hb hz)
    have h := post_star H S hk ha hK₀ hδ hδ' hu hc hCL hes her hd hd' hv hR (hs z) hh
    have hq : b*es = 4*(K₀*(es+CL/er))*d := by
      unfold b StepLine.extractPrice; field_simp
    unfold R
    rw [push_rep U hU,hq]
    exact h
  rw [← he',show q = ENNReal.ofReal (4*b) by unfold q b; congr 1; ring]
  exact line_cost (p := p) (h := t) (q := none) hes hf hp.le R hJ he hc'

end
end ConformalPhi4.BMS.Joint
