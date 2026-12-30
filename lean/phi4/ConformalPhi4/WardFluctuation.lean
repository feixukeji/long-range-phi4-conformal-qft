import ConformalPhi4.WardShift

/-! §9.3。真实的涨落和在复直线 K + z w 上的两种估计。 -/

open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling
noncomputable section

variable {σ : ℕ} {hσ : 2 ≤ σ} {L i : ℕ}
  (K w : ∀ X, Activity σ hσ X)

def perturb (z : ℂ) (X : Finset Blk) : Activity σ hσ X := (K X).add ((w X).smul z)

def lineSize (L i : ℕ) (p h κ t : ℝ) (z : ℂ) : ℝ≥0∞ × ℝ≥0∞ :=
  (globalFieldNorm L i p h κ (fun X => K X) +
      ENNReal.ofReal ‖z‖ * globalFieldNorm L i p h κ (fun X => w X),
    globalZeroNorm L i p t (fun X => K X) +
      ENNReal.ofReal ‖z‖ * globalZeroNorm L i p t (fun X => w X))

theorem perturb_le (L i : ℕ) (p h κ t : ℝ) (z : ℂ) :
    globalFieldNorm L i p h κ (fun X => perturb K w z X) ≤ (lineSize K w L i p h κ t z).1 ∧
    globalZeroNorm L i p t (fun X => perturb K w z X) ≤ (lineSize K w L i p h κ t z).2 := by
  have liftN (a b d : Finset Blk → ℝ≥0∞) (hd : ∀ X, d X ≤ a X + ENNReal.ofReal ‖z‖ * b X) :
      polymerNorm L i p d ≤ polymerNorm L i p a + ENNReal.ofReal ‖z‖ * polymerNorm L i p b := by
    let v := fun X => ENNReal.ofReal ‖z‖ * b X
    refine (polymerNorm_mono_poly (v := a + v) (fun X _ => hd X)).trans ?_
    exact (polymerNorm_add_le L i p a v).trans_eq (by unfold v; rw [polymerNorm_mul])
  constructor
  · refine liftN _ _ _ fun X => ?_
    exact (fieldNorm_add_le h κ (K X) ((w X).smul z)).trans
      (add_le_add le_rfl (fieldNorm_smul_le h κ z (w X)))
  · refine liftN _ _ _ fun X => ?_
    exact (fieldJet_add_le (K X) ((w X).smul z) t 0).trans
      (add_le_add le_rfl (fieldJet_smul_le z (w X) t 0))

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {hL : Odd L}

set_option maxHeartbeats 800000 in
/-- 两个小量条件各自只控制对应的输出。零场分支只要求全场范数有限。 -/
theorem fluctuation_perturb
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ')
    {g m : ℂ} (hc : InCouplingRange A gbar (1/6) g m)
    (hs : SupportedOnPolymers L 0 (fun X => K X)) (hw : SupportedOnPolymers L 0 (fun X => w X))
    (P : ∀ l : Blk, DoubleActivity σ hσ {l})
    (hP : ∀ l : Blk, l.lev = 0 → ∀ φ : Field σ hσ {l},
      Measurable (fun ζ : Sm => P l (restrictSmooth σ hσ {l} ζ) φ)) (z : ℂ) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let α := fluctuationStrength L e κ'
    let s := lineSize K w L 0 0 h κ t z
    let b := s.1 + ⨆ l : {l : Blk // l.lev = 0}, jointNorm h κ α (fun ζ => P l.val ζ)
    let bstar := ENNReal.ofReal K₀ * (s.2 + ENNReal.ofReal ((t/h)^9) * s.1) +
      ⨆ l : {l : Blk // l.lev = 0}, fluctNorm t κ α (fun ζ => P l.val ζ)
    let R := fluctuationFor L hL e D.cov M.P g m (fun X => (perturb K w z X).shift) P
    b ≠ ⊤ → s.2 ≠ ⊤ →
      (b ≤ ENNReal.ofReal cL → globalFieldNorm L 1 p h κ R ≤ ENNReal.ofReal CL * b) ∧
      (bstar ≤ ENNReal.ofReal cL → globalZeroNorm L 1 p t R ≤ ENNReal.ofReal CL * bstar) := by
  intro h t α s b bstar R hb ht
  let U := perturb K w z
  have hU (X) (hx : ¬ IsPoly L 0 X) (ζ φ : Field σ hσ X) : (U X).shift ζ φ = 0 := by
    change K X (ζ + φ) + z • w X (ζ + φ) = 0
    have h₁ : K X (ζ+φ) = 0 := hs X hx _
    have h₂ : w X (ζ+φ) = 0 := hw X hx _
    rw [h₁,h₂,smul_zero,add_zero]
  obtain ⟨hf,ht'⟩ := perturb_le K w L 0 0 h κ t z
  have h₁ := (ENNReal.add_ne_top.mp hb).1
  have hF (X) (hx : IsPoly L 0 X) : fieldNorm h κ (U X) ≠ ⊤ :=
    ne_top_of_le_ne_top h₁ ((le_polymerNorm hL.pos le_rfl hx
      (fun X => fieldNorm h κ (U X))).trans hf)
  have hT (X) (hx : IsPoly L 0 X) : zeroFieldNorm t (U X) ≠ ⊤ :=
    ne_top_of_le_ne_top ht ((le_polymerNorm hL.pos le_rfl hx
      (fun X => zeroFieldNorm t (U X))).trans ht')
  obtain ⟨hfl,hst⟩ := S.fluctuationBound g m hc (fun X => (U X).shift) P hU
    (fun X _ => (U X).shift_measurable) hP
  obtain ⟨hfj,htj⟩ := H.polymer_shift hk ha U hF hT
  have hj : polymerNorm L 0 0 (fun X => jointNorm h κ α (fun ζ => (U X).shift ζ)) ≤ s.1 :=
    hfj.trans hf
  have hz : polymerNorm L 0 0 (fun X => fluctNorm t κ α (fun ζ => (U X).shift ζ)) ≤
      ENNReal.ofReal K₀ * (s.2 + ENNReal.ofReal ((t/h)^9) * s.1) :=
    htj.trans (mul_le_mul_of_nonneg_left
      (add_le_add ht' (mul_le_mul_of_nonneg_left hf zero_le)) zero_le)
  constructor
  · intro hsmall
    exact (hfl ((add_le_add hj le_rfl).trans hsmall)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hj le_rfl) zero_le)
  · intro hsmall
    have hf₀ (X) (hx : IsPoly L 0 X) : jointNorm h κ α (fun ζ => (U X).shift ζ) ≠ ⊤ :=
      ne_top_of_le_ne_top (hF X hx) (jointNorm_shift h hk ha _)
    have hp₀ (l : Blk) (hl : l.lev = 0) : jointNorm h κ α (fun ζ => P l ζ) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mp hb).2
        (le_iSup (fun x : {x : Blk // x.lev = 0} => jointNorm h κ α (fun ζ => P x.val ζ)) ⟨l,hl⟩)
    exact (hst hf₀ hp₀ ((add_le_add hz le_rfl).trans hsmall)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hz le_rfl) zero_le)

end
end ConformalPhi4.BMS
