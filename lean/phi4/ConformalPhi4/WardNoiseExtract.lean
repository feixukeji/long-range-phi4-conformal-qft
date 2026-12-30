import ConformalPhi4.WardNoisePost
import ConformalPhi4.WardExtractRest

/-! The B11 bound for extraction of any anchored increment, with the
same extraction data as for the unperturbed step. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
open Polymer Reblock Extraction Cluster ActBound
variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
  {ho : Odd L} {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y) {S : Finset Label}
  (hc : InCouplingRange A gbar (1/6) u.g u.m)

variable {cL es er δ η : ℝ} (S₀ : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ ho e gbar p η D M)
  (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange L A A κ c e gbar δ η u)
  (hK₀ : 0 < K₀) (hC : 0 < CL) (hes : 0 < es) (her : 0 < er)
  (hK : SupportedOnPolymers L 1 (fun X => K X))
  {V : RemainderData σ hσ} (hv : SupportedOnPolymers L 1 V) (hy : At y V)
  (hr : ∀ X, Regular (V X))

include H hk ha hr in
theorem push_regular (ho : Odd L) (z : ℂ) (X) :
    Regular (push L e D.cov M.P u K V z X) := by
  choose U hU using hr
  rw [push_rep U hU]
  exact H.background_regular hk ha ho _ _ _

include H hk ha hr in
theorem send_regular (ho : Odd L) (X) :
    Regular (send L e D.cov M.P u K V X) :=
  (push_regular H hk ha hr ho 1 X).sub (push_regular H hk ha hr ho 0 X)

include H hk ha hc S₀ hδ hδ' hu hK₀ hC hes her hK hv hy hr in
theorem send_bound :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let N (F : RemainderData σ hσ) := globalFieldNorm L 1 (p+4) h κ F
    let Q (F : RemainderData σ hσ) := globalZeroNorm L 1 (p+4) t F
    let q := ENNReal.ofReal (4 * StepLine.extractPrice K₀ CL es er)
    let F := send L e D.cov M.P u K V
    (N (fun X => K X) ≤ ENNReal.ofReal (es/2) → N V ≠ ⊤ →
      globalFieldNorm L 1 p h κ F ≤ q * N V) ∧
    (Q (fun X => K X) ≤ ENNReal.ofReal (es/2) → Q V ≠ ⊤ →
      globalZeroNorm L 1 p t F ≤ q * Q V) := by
  intro h t N Q q F
  choose U hU using hr
  have hUs : SupportedOnPolymers L 1 (fun X => U X) := by
    rw [show (fun X => (U X).toFun) = V from funext hU]; exact hv
  have hs (z) : SupportedOnPolymers L 1 (fun X => perturb K U z X) := by
    intro X hx φ
    change K X φ + z * U X φ = 0
    rw [show K X φ = 0 from hK X hx _,show U X φ = 0 from hUs X hx _,mul_zero,add_zero]
  have hb (z) := H.background_bound hk ha S₀ hδ hδ' hu hc _ (hs z)
  obtain ⟨hr₁,hr₂,_⟩ := S₀.extractionStability δ u hδ hδ' hu
  let d := StepLine.extractPrice K₀ CL es er
  have hd : 0 < d := by unfold d StepLine.extractPrice; positivity
  have hcap {x : ℝ≥0∞} {a : ℝ} (hx : x ≤ ENNReal.ofReal es) (ha : er ≤ a) :
      ENNReal.ofReal K₀ * (x + ENNReal.ofReal (CL/a)) ≤ ENNReal.ofReal (d*es) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hx (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left hC.le her ha))) zero_le).trans_eq ?_
    unfold d StepLine.extractPrice
    rw [div_mul_cancel₀ _ hes.ne',ENNReal.ofReal_mul hK₀.le,
      ENNReal.ofReal_add hes.le (by positivity)]
  have he := push_eq (ho := ho) (M := M) (u := u) (K := K) hy
  have hg := push_regular (M := M) (K := K) (u := u) H hk ha (fun X => ⟨U X,hU X⟩) ho
  have h₁ (z) := perturb_le K U L 1 (p+4) h κ t z
  have h₂ : (fun X => (U X).toFun) = V := funext hU
  constructor
  · intro hbase hfin
    refine line_cost (p := p) (h := h) (q := some κ) hes hfin hd.le _ hg he (fun z hz => ?_)
    rw [push_rep U hU]
    rw [← h₂] at hz
    have h₃ := (h₁ z).1.trans (add_halves_le hes hbase hz)
    exact ((hb z).1 h₃).trans (hcap h₃ hr₁)
  · intro hbase hfin
    refine line_cost (p := p) (h := t) (q := none) hes hfin hd.le _ hg he (fun z hz => ?_)
    rw [push_rep U hU]
    rw [← h₂] at hz
    have h₃ := (h₁ z).2.trans (add_halves_le hes hbase hz)
    exact ((hb z).2 h₃).trans (hcap h₃ hr₂)

end
end ConformalPhi4.BMS.Joint
