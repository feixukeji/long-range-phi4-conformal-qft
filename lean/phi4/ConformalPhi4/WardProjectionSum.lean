import ConformalPhi4.WardProjectionWeight
import ConformalPhi4.Volume.MarkInput

/-! Summation of the first projection over all fine supports. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
variable {K₁ K₀ Kv CL A κ' c G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (hh : 0 < activityRadius c gbar)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  (ho : Odd L) (hl : 32 ≤ L) (he : e ≤ 1/5)
  (hz : IsPoly L 1 Z) (hsmall : Z.card ≤ 8)
  (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
variable {g m : ℂ} {y : Blk} {n : ℕ}
  (ha : 0 ≤ fluctuationStrength L e κ')
  (hc : InCouplingRange A gbar (1/6) g m)
  (hv : ‖densityZero g m (ctAt L e D.cov)‖ ≤ Real.log 2)
  (w : ∀ X, Activity σ hσ X)
  (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (ht : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
  (hn : n = 1 ∨ n = 2 ∧ ∀ X φ, w X (-φ) = w X φ)

lemma weighted_sum {F : ∀ Z, Finset Blk → Field σ hσ Z → ℂ} (r : ℝ) (q : Option ℝ)
    {a : ℝ≥0∞} (b : Finset Blk → ℝ≥0∞) {v : RemainderData σ hσ}
    (heq : ∀ Z, IsPoly L 1 Z → v Z = fun φ => ∑ X ∈ legalFibre L y Z, F Z X φ)
    (hF : ∀ Z, IsPoly L 1 Z → ∀ X ∈ legalFibre L y Z, Regular (F Z X) ∧
      polymerWeight L 0 Z * localCost r q (F Z X) ≤ a * (polymerWeight L 0 X * b X)) :
    globalCost L 1 0 r q v ≤ a * polymerNorm L 0 0 b := by
  refine cover_sum (y := y) fun Z hz => ?_
  rw [heq Z hz]
  refine (mul_le_mul_of_nonneg_left
    (localCost_sum _ (fun X hx => (hF Z hz X hx).1) r q) zero_le).trans ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun X hx => (hF Z hz X hx).2

include H hk hh hg hd ho hl he ha hc hv hf ht hn in
theorem sum_pieces (hL : (4096:ℝ)^9 ≤ L) (he₀ : 0 ≤ e)
    {v : RemainderData σ hσ} (heq : ∀ Z, IsPoly L 1 Z → v Z = fun φ =>
      ∑ X ∈ legalFibre L y Z, piece ho e D.cov M.P g m w Z X φ) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := factor n L e G
    let f := globalFieldNorm L 0 0 h κ (fun X => w X)
    globalFieldNorm L 1 0 h κ v ≤ a * f ∧
    globalZeroNorm L 1 0 t v ≤ a * ENNReal.ofReal K₀ *
      (globalZeroNorm L 0 0 t (fun X => w X) + ENNReal.ofReal ((t/h)^9) * f) := by
  intro h t a f
  have hF (Z) (hz : IsPoly L 1 Z) (X) (hX : X ∈ legalFibre L y Z) :=
    weighted_piece H hk hh hg hd ho hl he hz ha hc hv w hf ht hn hL he₀ hX
  refine ⟨weighted_sum h (some κ) (fun X => fieldNorm h κ (w X)) heq
    (fun Z hz X hx => ⟨(hF Z hz X hx).1,(hF Z hz X hx).2.1⟩),?_⟩
  refine (weighted_sum (a := a) t none (fun X => ENNReal.ofReal K₀ * starExpense h t κ w X)
    heq (fun Z hz X hx => ⟨(hF Z hz X hx).1,(hF Z hz X hx).2.2⟩)).trans ?_
  rw [polymerNorm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact (polymerNorm_add_le L 0 0 (fun X => zeroFieldNorm t (w X))
    (fun X => ENNReal.ofReal ((t/h)^9) * fieldNorm h κ (w X))).trans_eq (by
      rw [polymerNorm_mul]; rfl)

end
end ConformalPhi4.BMS.Projection

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 900000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}

lemma coefficient_match (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (k : Family A) (X) :
    coefficient A g m n (values k) X =
      Projection.coefficient P.L ε A.J.D.cov A.J.M.P (A.input g m n).g (A.input g m n).m (k X) := by
  simp only [coefficient,Projection.coefficient,Projection.matchZero,meanMark,add_zero,
    Projection.tilde,values]

theorem constant_sum (T : StepLine A.J.M P.odd (A.input g m n) K k y)
    (hs : SupportedOnPolymers P.L 0 (values k)) (hy : ∀ X, y ∉ X → ∀ φ, k X φ = 0)
    (Z) (hz : IsPoly P.L 1 Z) :
    (T.bare - constantTerm A g m n (values k)) Z = fun φ =>
      ∑ X ∈ legalFibre P.L y Z, Projection.piece P.odd ε A.J.D.cov A.J.M.P
        (A.input g m n).g (A.input g m n).m k Z X φ := by
  let u := A.input g m n
  let S := (kids P.L Z).powerset.filter fun X => X.card ≤ 8 ∧ cover P.L X = Z
  let a := coefficient A g m n (values k)
  have he : (∑ X ∈ S, a X) = ∑ X ∈ (legalFibre P.L y Z).filter (fun X => X.card ≤ 8), a X := by
    symm
    refine sum_subset ?_ ?_
    · intro X hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨h₃,_,h₄⟩ := mem_filter.mp (mem_filter.mp h₁).1
      exact mem_filter.mpr ⟨h₃,h₂,h₄⟩
    intro X hx hn
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hx
    have hzero : ∀ φ, values k X φ = 0 := by
      by_cases hX : IsPoly P.L 0 X
      · exact hy X fun h => hn (mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h₁,h,h₃⟩,hX⟩,h₂⟩)
      · exact hs X hX
    simp only [a,coefficient,hzero,integral_zero,zero_mul]
  funext φ
  have hw : constantTerm.coarsePotentialAll P.L ε A.J.D.cov u.g u.m φ =
      Projection.coarse P.L ε A.J.D.cov u.g u.m φ :=
    Projection.sum_cells _ _ _ φ
  simp only [Pi.sub_apply,T.bare_eq_principal hs hy hz,principalMap,constantTerm,if_pos hz,
    Projection.piece,sum_sub_distrib]
  change _ - (∑ X ∈ S, a X) * Complex.exp (-constantTerm.coarsePotentialAll P.L ε A.J.D.cov u.g u.m φ)
    = _ - _
  rw [he,hw,sum_mul,sum_filter]
  simp only [a,coefficient_match]
  rfl

end
end ConformalPhi4.Volume
