import ConformalPhi4.Point.BarePayoff

/-! 同一初始连通簇上任意多次场插入的实际锚定活动度。
保留奇偶性、备用权、精确读数和单点时的 Wick 公式。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Limit Classical Dynamics FSp
open Dynamics.Frame EndPoint
set_option maxHeartbeats 2500000
set_option maxRecDepth 5800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B : ℝ} {A : D.Dynamics P ε} {X : Finset Blk}
  {n : ℕ} {F : Dynamics.Frame A g μ C B} {U : PairPlan P} {ν : Law}
  {y : Blk} {s : Finset (Fin n)}

def clusterCost (A : D.Dynamics P ε) (j r : ℕ) :=
  ((2:ℝ)^r * (P.L:ℝ)^(5*r)) * ((1+A.S.rg.h)^j * (1+highCost A j) * 2^r)

lemma clusterCost_nn (A : D.Dynamics P ε) (j r : ℕ) : 0 ≤ clusterCost A j r := by
  have := h_positive A
  have := highCost_nn A j
  unfold clusterCost; positivity

def clusterTotal (A : D.Dynamics P ε) (n : ℕ) :=
  ∑ j ∈ range (n+1), ∑ r ∈ range (n+1), clusterCost A j r

lemma cluster_le (A : D.Dynamics P ε) {j r n : ℕ} (hj : j ≤ n) (hr : r ≤ n) :
    clusterCost A j r ≤ clusterTotal A n :=
  (single_le_sum (s := range (n+1)) (f := clusterCost A j) (fun _ _ => clusterCost_nn ..)
    (mem_range.mpr (Nat.lt_succ_of_le hr))).trans
    (single_le_sum (s := range (n+1)) (f := fun k => ∑ r ∈ range (n+1), clusterCost A k r)
      (fun _ _ => sum_nonneg fun _ _ => clusterCost_nn ..) (mem_range.mpr (Nat.lt_succ_of_le hj)))

def rawBlock (A : D.Dynamics P ε) (g μ : ℝ) (X : Finset Blk)
    (x : Fin n → E3) (β : s → X) : Data A :=
  pin A X (densityMark A g μ X (fun φ =>
    ∏ j : s, ((Wick.evaluate (β j) (x j) φ:ℝ):ℂ)))

lemma cluster_input (F : Dynamics.Frame A g μ C B) (hX : IsPoly P.L 0 X) (hy : y ∈ X)
    (hN : X.card ≤ n) (x : Fin n → E3) (β : s → X)
    (hx : ∀ i : s, x i ∈ cube (β i).val.pos) :
    ∃ v : RealAt A y, v.val.val = rawBlock A g μ X x β ∧
      Parity A ((-1:ℂ)^s.card) v.val.val ∧ Spare v.val (clusterTotal A n) := by
  let l := fun i : s => pointLinear (A.trace_bound hX.2) (β i) (zeroIndex 2) ⟨x i,hx i⟩
  have hr (i) : Regular (fun φ => l i φ) :=
    Regular.of_comp (f := id) (l i) (pointLinear_bound _ _ _ _) contDiff_id
  let u := fun φ => ∏ i, l i φ
  have hu (φ) : fieldJet A.S.rg.h u φ ≤
      ENNReal.ofReal ((directionNorm A.S.rg.σ A.S.rg.hσ X φ + A.S.rg.h)^s.card) := by
    refine (fieldJet_prod_le (h_positive A).le univ (fun i _ => hr i) φ).trans ?_
    have h := prod_le_prod' (s := univ)
      (fun i _ => linear_jet (l i) (pointLinear_bound _ _ _ _) (h_positive A).le φ)
    rw [prod_const,card_univ,Fintype.card_coe] at h
    rw [ENNReal.ofReal_pow (add_nonneg (apply_nonneg _ _) (h_positive A).le)]
    exact h
  obtain ⟨h₁,h₂⟩ := allMonomial_cost F.critical F.small.1.1 hX (Regular.prod univ (fun i _ => hr i)) hu
  have hn : 0 ≤ clusterTotal A n := sum_nonneg fun _ _ => sum_nonneg fun _ _ => clusterCost_nn ..
  have hc := cluster_le A (show s.card ≤ n by simpa using card_le_univ s) hN
  have ht : Volume.large A 0 1 P.κ (rawBlock A g μ X x β) ≤ ENNReal.ofReal (clusterTotal A n) := by
    refine (pin_cost (densityMark A g μ X u)).trans ((mul_le_mul_of_nonneg_left h₂ zero_le).trans ?_)
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hc)
    have hp := h_positive A
    have := highCost_nn A s.card
    rw [clusterCost,ENNReal.ofReal_mul (by positivity)]
    simp [polymerWeight,allMonoCost]
  have hR (φ) : conj (u φ) = u φ := by
    unfold u
    rw [map_prod]
    exact prod_congr rfl fun _ _ => Complex.conj_ofReal _
  have hs (φ) : u (-φ) = (-1:ℂ)^s.card * u φ := by
    simp only [u,map_neg,prod_neg,card_univ,Fintype.card_coe]
  refine pin_vector hX hy (densityMark A g μ X u) h₁ ?_ ?_ hn ht F.small
  · intro φ
    have ha := A.input_real g μ 0
    simp only [densityMark,hR,map_mul,← Complex.exp_conj,map_neg,EndPoint.potentialAt,
      Reality.potential_real (Complex.conj_eq_iff_im.mpr ha.1) (Complex.conj_eq_iff_im.mpr ha.2.1)]
  intro φ
  simp only [densityMark,hs,EndPoint.potentialAt,BMS.potential_neg MeasurableSet.univ,mul_assoc]

lemma cluster_pinned (hX : IsPoly P.L 0 X) (hy : y ∈ X) {x : Fin n → E3} {β : s → X}
    {v : RealAt A y} (hv : v.val.val = rawBlock A g μ X x β) :
    PinnedAt A y X (A.representative v.val) := by
  refine ⟨hy,hX,rep_input (hX.2 _ hy) v.val,fun Y hY φ => ?_⟩
  rw [show values (A.representative v.val) = v.val from rep_eq _,hv,rawBlock,pin_off _ hY]

lemma cluster_read (A : D.Dynamics P ε) (g μ : ℝ) (x : Fin n → E3) (β : s → X)
    (hx : ∀ i : s, x i ∈ cube (β i).val.pos) (φ : Sm) :
    observable A g μ X (rawBlock A g μ X x β) φ = ∏ i ∈ s, ((φ:E3 → ℝ) (x i) : ℂ) := by
  rw [observable,sum_eq_single_of_mem X (mem_powerset.mpr subset_rfl)]
  · dsimp only
    rw [rawBlock,pin_self,densityMark]
    change _ * Complex.exp (-EndPoint.potentialAt A g μ 0 X _) *
      Complex.exp (EndPoint.potentialAt A g μ 0 X _) = _
    rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one,← prod_attach s (fun i => ((φ:E3 → ℝ) (x i) : ℂ))]
    refine prod_congr rfl fun i _ => ?_
    rw [Wick.evaluate,trace_restrictSmooth _ _ _ (hx i),show (zeroIndex 2).val = 0 from rfl,pa_zero]
  intro Y _ hy
  simp only [rawBlock,pin_off _ hy,zero_mul]

lemma rawBlock_one (A : D.Dynamics P ε) (g μ : ℝ) (x : Fin n → E3) (i : Fin n) (y : Blk)
    (β : ↥({i} : Finset (Fin n)) → ↥({y} : Finset Blk)) :
    rawBlock A g μ {y} x β = wickData A g μ 0 y (x i) .linear := by
  funext Y
  by_cases h : Y = {y}
  · subst Y
    rw [rawBlock,pin_self,wickData,Wick.at_anchor]
    funext φ
    have he : (univ : Finset (↥({i} : Finset (Fin n)))) = {⟨i,mem_singleton_self _⟩} := by
      ext j; simp [Subtype.ext_iff,mem_singleton.mp j.property]
    have hy : β ⟨i,mem_singleton_self _⟩ = Wick.anchor y :=
      Subtype.ext (mem_singleton.mp (β _).property)
    rw [densityMark,he,prod_singleton,hy]; rfl
  rw [rawBlock,pin_off _ h,wickData,Wick.off h]

end
end ConformalPhi4.Point
