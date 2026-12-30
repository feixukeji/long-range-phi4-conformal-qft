import ConformalPhi4.BMS.LinearTerm

/-! 固定输出根，再对其细块子块求和。每个细聚合物的父覆盖唯一。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Linear
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}
  {K₁ K Kᵥ Cₗ A κ κ' c cmin G ε d p η δ h t r : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}
local notation "H₀" => activityRadius c d
local notation "T₀" => referenceRadius L ε
local notation "Δ" => scalingDimension ε

private lemma children (ho : Odd L) (x : Blk) :
    ((kids L {x}).card : ℝ) ≤ 27*(L:ℝ)^3 := by
  have h := card_kids_le (L := L) {x}
  rw [card_singleton,one_mul] at h
  have h' : (2*L+1)^3 ≤ (3*L)^3 := Nat.pow_le_pow_left (by have := ho.pos; omega) _
  have he : ((kids L {x}).card:ℝ) ≤ (3*(L:ℝ))^3 := by exact_mod_cast h.trans h'
  exact he.trans_eq (by ring)

private lemma roots (ho : Odd L) (x : Blk) (hx : x.lev = 1)
    (S : Finset (Finset Blk)) (b : Finset Blk → ℝ≥0∞)
    (hs : ∀ X ∈ S, IsPoly L 0 X ∧ x ∈ X.image (up (L := L))) :
    ∑ X ∈ S, polymerWeight L 0 X * b X ≤
      ENNReal.ofReal (27*(L:ℝ)^3) * polymerNorm L 0 0 b := by
  let f X := polymerWeight L 0 X * b X
  refine le_trans (b := ∑ y ∈ kids L {x}, ∑ X ∈ S.filter (fun X => y ∈ X), f X) ?_ ?_
  · simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun X hX => ?_
    obtain ⟨y,hy,he⟩ := mem_image.mp (hs X hX).2
    have hmem : y ∈ kids L {x} := (mem_kids ho (i := 0)
      (show ∀ l ∈ ({x}:Finset Blk), l.lev = 1 by simpa using hx)).mpr (mem_singleton.mpr he)
    refine le_trans ?_ (single_le_sum (f := fun z => if z ∈ X then f X else 0)
      (fun _ _ => zero_le) hmem)
    rw [if_pos hy]
  · refine (sum_le_sum fun y _ => root_sum (y := y) b (S.filter (fun X => y ∈ X))
      (fun X h => ⟨(hs X (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((ENNReal.ofReal_natCast _).symm.trans_le
      (ENNReal.ofReal_le_ofReal (children ho x))) zero_le

lemma global (ho : Odd L) {f b : Finset Blk → ℝ≥0∞} {a : ℝ≥0∞}
    (hf : ∀ Z, IsPoly L 1 Z → polymerWeight L 0 Z * f Z ≤
      a * ∑ X ∈ fibre L Z, polymerWeight L 0 X * b X) :
    polymerNorm L 1 0 f ≤ a * (ENNReal.ofReal (27*(L:ℝ)^3) * polymerNorm L 0 0 b) := by
  refine iSup_le fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let F := fun Z : {Z : Finset Blk // IsPoly L 1 Z ∧ x.val ∈ Z} => fibre L Z.val
  have hdisj : (↑S : Set _).PairwiseDisjoint F := by
    intro Y _ Z _ hn
    exact disjoint_left.mpr fun {X} h k => hn (Subtype.ext ((info h).2.symm.trans (info k).2))
  refine (sum_le_sum fun Z _ => hf Z.val Z.property.1).trans ?_
  rw [← mul_sum,← sum_biUnion hdisj]
  refine mul_le_mul_of_nonneg_left (roots ho _ x.property _ b ?_) zero_le
  intro X hx
  obtain ⟨Z,_,h⟩ := mem_biUnion.mp hx
  exact ⟨(info h).1,(info h).2.symm ▸ Z.property.2⟩

lemma field_sum (S : Finset (Finset Blk)) (F : Finset Blk → Field σ hσ Z → ℂ)
    (hs : ∀ X ∈ S, ContDiff ℝ n (F X)) (h κ : ℝ) :
    fieldNorm n h κ (fun φ => ∑ X ∈ S, F X φ) ≤ ∑ X ∈ S, fieldNorm n h κ (F X) := by
  refine iSup_le fun φ => ?_
  have he := (ENNReal.ofReal_pos.mpr (show 0 < largeReg κ φ from Real.exp_pos _)).ne'
  rw [ENNReal.div_le_iff he ENNReal.ofReal_ne_top,sum_mul]
  exact (Fluct.jet_sum S F hs h φ).trans (sum_le_sum fun X _ =>
    (ENNReal.div_le_iff he ENNReal.ofReal_ne_top).mp
      (le_iSup (fun ψ => fieldJet n h (F X) ψ / ENNReal.ofReal (largeReg κ ψ)) φ))

def constant (n : ℕ) (K₁ K cmin G : ℝ) :=
  27*24300*(baseCost n K₁ K cmin G).toReal

lemma constant_pos (n : ℕ) (K₁ K cmin G : ℝ) : 0 < constant n K₁ K cmin G := by
  exact mul_pos (by norm_num) (ENNReal.toReal_pos
    (zero_lt_one.trans_le baseCost_ge).ne' baseCost_fin)

lemma rate (ho : Odd L) :
    baseCost n K₁ K cmin G * ENNReal.ofReal (delta L Δ) * ENNReal.ofReal (27*(L:ℝ)^3) =
      ENNReal.ofReal (constant n K₁ K cmin G * (L:ℝ)^(-(1-ε)/2)) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  have hδ := delta_pos ho Δ
  have he : delta L Δ * (27*(L:ℝ)^3) = (27*24300) * (L:ℝ)^(-(1-ε)/2) := by
    unfold delta Projection.evenRate
    rw [show 2*(12150*(L:ℝ)^(-(2*Δ+2))) * (27*(L:ℝ)^3) =
      (27*24300) * ((L:ℝ)^(-(2*Δ+2)) * (L:ℝ)^3) by ring,
      ← Real.rpow_natCast (L:ℝ) 3,← Real.rpow_add hp]
    congr 2; unfold scalingDimension; push_cast; ring
  rw [mul_assoc,← ENNReal.ofReal_mul hδ.le,he,constant,
    mul_comm (27*24300:ℝ) (baseCost ..).toReal,mul_assoc (baseCost ..).toReal,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal baseCost_fin]

namespace Setup

theorem sum_bound (B : Setup n K₁ K Kᵥ Cₗ A κ κ' c cmin G σ L hσ ε d p η δ D M u)
    (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L) :
    let R := linearPart L ho ε D.cov M.P u
    let b := ENNReal.ofReal (constant n K₁ K cmin G * (L:ℝ)^(-(1-ε)/2))
    (∀ Z, IsPoly L 1 Z → ContDiff ℝ n (R Z)) ∧
    globalFieldNorm n L 1 0 H₀ κ R ≤ b * globalFieldNorm n L 0 0 H₀ κ u.R ∧
    globalZeroNorm n L 1 0 T₀ R ≤ b * polymerNorm L 0 0 (fun X => star n H₀ T₀ κ (u.R X)) := by
  intro R b
  let F := term ho ε D.cov M.P u
  let a := baseCost n K₁ K cmin G * ENNReal.ofReal (delta L Δ)
  have he : b = a * ENNReal.ofReal (27*(L:ℝ)^3) := (rate ho).symm
  have hb (Z) (hz : IsPoly L 1 Z) (X) (hx : X ∈ fibre L Z) := B.weighted_term ho hl hz hx
  have hs (Z) (hz : IsPoly L 1 Z) (X) (hx : X ∈ fibre L Z) : ContDiff ℝ n (F Z X) :=
    (hb Z hz X hx).1
  rw [he,mul_assoc a,mul_assoc a]
  refine ⟨fun Z hz => ?_,Linear.global ho (fun Z hz => ?_),Linear.global ho (fun Z hz => ?_)⟩
  · unfold R
    rw [assemble ho hz]
    exact ContDiff.sum (hs _ hz)
  · unfold R
    rw [assemble ho hz]
    refine (mul_le_mul_of_nonneg_left (field_sum _ _ (hs Z hz) H₀ κ) zero_le).trans ?_
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun X hx => (hb Z hz X hx).2.1
  · unfold R
    rw [assemble ho hz]
    refine (mul_le_mul_of_nonneg_left (Fluct.jet_sum _ _ (hs Z hz) T₀ 0) zero_le).trans ?_
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun X hx => (hb Z hz X hx).2.2

end Setup
end
end ConformalPhi4.BMS.Order.Linear
