import ConformalPhi4.Limit.RootGap

/-! 末端单标记的两个带根和。第二个和含洞比值的连通二阶导数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {i : ℕ}

def holeSecond (A : D.Dynamics P ε) (g μ : ℝ) (i : ℕ) (z : E3) (X : Finset Blk) :=
  let h := rootDir D (euclid z)
  limUnder atTop (fun k => d₂ (boxRatio A g μ i X k) h h)

theorem Terminal.hole_second (ht : Terminal A g μ C i) (z : E3)
    (hx : IsPoly P.L 0 X) (ho : origin 0 ∈ X) :
    let h := rootDir D (euclid z)
    Tendsto (fun k => d₂ (boxRatio A g μ i X k) h h) atTop (𝓝 (holeSecond A g μ i z X)) ∧
    ‖holeSecond A g μ i z X‖ ≤ C * ε * 2^X.card * (2:ℝ)^(-rootGap X z) := by
  have hd := root_direction D (euclid z)
  obtain ⟨v,hv,hb⟩ := (ht.jet X _ hx.2 (root_layer _) ((root_card _).trans (by decide)) _
    (root_gap P.odd.pos hx ho z) _ hd).2 _ hd
  intro h
  rw [holeSecond,hv.limUnder_eq]; exact ⟨hv,hb⟩

def rootReadTerm (A : D.Dynamics P ε) (g μ : ℝ) (i j : ℕ) (z : E3) (w : Data A)
    (X : Finset Blk) : ℂ :=
  if IsPoly P.L 0 X ∧ origin 0 ∈ X then
    rootActivity A w z j X * hole A g μ i X +
      (if j = 2 then w X 0 * holeSecond A g μ i z X else 0)
  else 0

def rootRead (A : D.Dynamics P ε) (g μ : ℝ) (i j : ℕ) (z : E3) (w : Data A) :=
  (∑' X, rootReadTerm A g μ i j z w X).re

def readCost (A : D.Dynamics P ε) (C : ℝ) (j : ℕ) :=
  8 * (derivativeCost A j + |C*ε|)

lemma readCost_nn (A : D.Dynamics P ε) (C : ℝ) (j : ℕ) : 0 ≤ readCost A C j :=
  mul_nonneg (by norm_num) (add_nonneg (derivativeCost_nn _ _) (abs_nonneg _))

theorem Terminal.root_term (ht : Terminal A g μ C i) (w : Data A) (z : E3) {j : ℕ}
    (hj : 1 ≤ j) (hj' : j ≤ 9) (X : Finset Blk) {b : ℝ} (hn : 0 ≤ b)
    (hi : IsPoly P.L 0 X → origin 0 ∈ X → fieldJet A.S.rg.h (w X) 0 ≤ ENNReal.ofReal b) :
    ‖rootReadTerm A g μ i j z w X‖ ≤ (derivativeCost A j + |C*ε|) * 8 * spaceWeight z *
      (8^X.card * b) := by
  have hd := derivativeCost_nn A j
  have hz := spaceWeight_pos z
  rw [rootReadTerm]
  split
  swap
  · rw [norm_zero]; positivity
  rename_i h
  obtain ⟨hx,ho⟩ := h
  let d := (2:ℝ)^(-rootGap X z)
  have hu : ‖(if j = 2 then w X 0 * holeSecond A g μ i z X else 0)‖ ≤
      b * (|C*ε| * 2^X.card * d) := by
    have h0 : 0 ≤ d := by unfold d; positivity
    split
    · have hl : ‖w X 0‖ ≤ b := by
        exact (ENNReal.ofReal_le_ofReal_iff hn).mp ((value_le_zero _ _).trans (hi hx ho))
      rw [norm_mul]
      exact mul_le_mul hl ((ht.hole_second z hx ho).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_abs_self _) (by positivity)) h0)) (norm_nonneg _) hn
    rw [norm_zero]; positivity
  have h₁ : ‖rootActivity A w z j X * hole A g μ i X‖ ≤
      d * (derivativeCost A j * b) * 2^X.card := by
    rw [norm_mul]
    exact mul_le_mul (rootActivity_bound w hn (hi hx ho) z hj hj' hx ho) (ht.bound X hx.2)
      (norm_nonneg _) (by unfold d; positivity)
  refine (norm_add_le ..).trans ((add_le_add h₁ hu).trans ?_)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (gap_cost X z)
    (by positivity : 0 ≤ (derivativeCost A j + |C*ε|) * b)).trans_eq (by ring))
  unfold d; ring

def RootSize (A : D.Dynamics P ε) (w : Data A) (B : ℝ) :=
  ∃ b : Finset Blk → ℝ, (∀ X, 0 ≤ b X) ∧
    (∀ X, IsPoly P.L 0 X → origin 0 ∈ X → fieldJet A.S.rg.h (w X) 0 ≤ ENNReal.ofReal (b X)) ∧
    ∀ S : Finset (Finset Blk), ∑ X ∈ S, 8^X.card * b X ≤ B

lemma base_eight (P : Plan N) : 8 ≤ base P := (by norm_num : (8:ℝ) ≤ 65536^5).trans
    (pow_le_pow_left₀ (by norm_num) P.large _)

lemma rootSize_center (w : Center A) : RootSize A w.val (8 * normH w) := by
  refine ⟨localSize w,fun _ => ENNReal.toReal_nonneg,fun X _ _ => ?_,
    center_sum w (by norm_num) (base_eight P)⟩
  rw [localSize_eq]
  simpa [largeReg,gradientEnergy] using fieldJet_le_fieldNorm_mul A.S.rg.h P.κ (w.val X) 0

theorem Terminal.root_bound (ht : Terminal A g μ C i) {w : Data A} {B : ℝ}
    (hw : RootSize A w B) (z : E3) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 9) :
    Summable (rootReadTerm A g μ i j z w) ∧
      |rootRead A g μ i j z w| ≤ readCost A C j * B * spaceWeight z := by
  obtain ⟨b,hb,hi,hs⟩ := hw
  let a := (derivativeCost A j + |C*ε|) * 8 * spaceWeight z
  have ha : 0 ≤ a := by
    have := derivativeCost_nn A j
    have := spaceWeight_pos z
    unfold a; positivity
  have hp (X : Finset Blk) : 0 ≤ (8:ℝ)^X.card * b X := mul_nonneg (by positivity) (hb _)
  have hu := (summable_of_sum_le hp hs).mul_left a
  have h X := ht.root_term w z hj hj' X (hb X) (hi X)
  have hv := hu.of_norm_bounded h
  refine ⟨hv,(Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hv.norm).trans
    ((hv.norm.tsum_le_tsum h hu).trans ?_))⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le hp hs) ha).trans_eq
    (by unfold a readCost; ring)

end
end ConformalPhi4.Limit
