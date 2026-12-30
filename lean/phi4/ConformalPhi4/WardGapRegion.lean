import ConformalPhi4.WardGapInterpolation

/-! The point-weighted change of potential on a coarse set of up
to eight blocks, at both derivative radii. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
open Volume Wick EndPoint
variable {X Y Z : Finset Blk} {K : Family A}
  (H : A.Critical g m) (hr : A.WickReady) (hu : UnitsSmall P ε)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (h₈ : X.card ≤ 8)
variable (hm : ModeReady P ε) (hy : y.lev = 0) (odd : Bool)
  {v : A.V y} (hv : RealData v.val)
open BMS.Reality (RealData)
open Initial
variable (E : Operators A g m C B k y)
  (hL : (4096:ℝ)^9 ≤ P.L)
open BMS.Spatial
variable {z : E3} (hz : z ∈ cube y.pos)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

def prePotential (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) : Data A :=
  fun _ φ => potential Set.univ (A.preG g m k) (A.preM g m k) ((A.J.D.C:E3 → ℝ) 0) φ

lemma physical_product (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    (∏ y ∈ X, BMS.Unit.cell (A.physicalWeight g m k) φ y) =
      Complex.exp (-potentialAt A g m k X φ) := by
  rw [potentialAt,← cells_product]
  refine prod_congr rfl fun y hy => ?_
  rw [BMS.Unit.cell,dif_pos hy,singleWeight,dif_pos hy]
  rfl

def regionGap (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) : Data A := fun X φ =>
  Complex.exp (-potentialAt A g m (k+1) X φ) - Complex.exp (-A.prePotential g m k X φ)

lemma gap_top {a : ℝ} (_ha : 0 ≤ a) (h₈ : X.card ≤ 8) :
    (X.card:ℝ≥0∞)*2^X.card*ENNReal.ofReal a ≤ ENNReal.ofReal (8*2^8*a) := by
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow (by norm_num)]
  simp only [ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast h₈)
    (pow_le_pow_right₀ (by norm_num) h₈) zero_le zero_le) zero_le

include H hr hX h₈ in
theorem Critical.gap_region (k : ℕ) :
    fieldNorm A.S.rg.h P.κ (A.regionGap g m k X) ≤ ENNReal.ofReal (8*2^8*(fieldChange P*ε)) ∧
    zeroFieldNorm A.S.rg.t (A.regionGap g m k X) ≤ ENNReal.ofReal (8*2^8*(changePrice P*ε^2)) := by
  have hg : A.regionGap g m k X = fun φ =>
      (∏ y ∈ X, BMS.Unit.cell (A.physicalWeight g m (k+1)) φ y) -
      ∏ y ∈ X, BMS.Unit.cell (A.preWeight g m k) φ y := by
    funext φ; rw [physical_product,pre_product]; rfl
  have hp := H.physical_good hr.2.2 (k+1) hX
  have hq := H.pre_region hr hX k
  have hc := fieldChange_pos P
  have hd := changePrice_pos P
  have he := A.S.small.range.1
  rw [hg]
  exact ⟨(BMS.Unit.product_gap hp hq A.radius_pos.le (Or.inl rfl)
    (q := some P.κ) (by simpa using P.κp.le) (fun l hl => H.gap_field hr (hX.2 l hl) k)).trans
      (gap_top (by positivity) h₈),
    (BMS.Unit.product_gap hp hq (zero_le_one.trans A.ref_one) (Or.inr rfl)
      (q := none) (by simp) (fun l hl => H.gap_star hr (hX.2 l hl) k)).trans
        (gap_top (by positivity) h₈)⟩

def traceGapPrice (P : Plan N) := pointGap P.c P.G (8*2^8*fieldChange P)

lemma traceGapPrice_nn (P : Plan N) : 0 ≤ traceGapPrice P := Real.sqrt_nonneg _

include H hr hX hx h₈ hz in
theorem Critical.trace_gap (k : ℕ) :
    let f := fun φ : VX => (evaluate ⟨y,hx⟩ z φ:ℂ) * A.regionGap g m k X φ
    fieldNorm A.S.rg.h P.κ f ≤ ENNReal.ofReal (traceGapPrice P * Real.sqrt ε * A.S.rg.h) ∧
    zeroFieldNorm A.S.rg.t f ≤ ENNReal.ofReal ((8*2^8*changePrice P)*ε^2*A.S.rg.t) := by
  intro f
  have hV : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (blockRegion X)
      (potentialAt A g m (k+1) X) := by
    have h := (A.local_est.stability X 0 hX.2 (blockRegion X) (region_meas _)
      (Set.Subset.refl _) _ _ (H.couplings hr.2.2 (k+1))).1
    rw [potential_full] at h; exact h
  have hW : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (blockRegion X)
      (A.prePotential g m k X) := by
    have h := (A.local_est.stability X 0 hX.2 (blockRegion X) (region_meas _)
      (Set.Subset.refl _) _ _ (H.couplings hr.2.2 k)).2.2
    rw [potential_full,A.next] at h; exact h
  have hs := A.trace_bound hX.2
  have h₁ : Regular (potentialAt A g m (k+1) X) := hs.potential_regular MeasurableSet.univ _ _ _
  have h₂ : Regular (A.prePotential g m k X) := hs.potential_regular MeasurableSet.univ _ _ _
  obtain ⟨hf,ht⟩ := H.gap_region hr hX h₈ k
  constructor
  · have he := point_gap A.local_est P.κp.le A.S.pos hX h₈ P.cp A.alpha_nonneg
      h₁ h₂ hV hW hf ⟨y,hx⟩ hz
    have h₃ := growth_pos P.cp P.G 2
    have h₄ := fieldChange_pos P
    rw [pointGap,← mul_assoc (8*2^8:ℝ),← mul_assoc _ _ ε,Real.sqrt_mul (by positivity)] at he
    exact he
  have hj := read_bound ⟨y,hx⟩ hz hs (zero_lt_one.trans_le A.ref_one)
  have hb : zeroFieldNorm A.S.rg.t (fun φ : VX => (evaluate ⟨y,hx⟩ z φ : ℂ)) ≤
      ENNReal.ofReal A.S.rg.t := by
    have h := (hj 0 (zeroIndex 2)).2
    simp only [Projection.size,map_zero,zero_div,zero_add,ENNReal.ofReal_one,one_mul] at h
    exact h
  have h₃ : Regular (A.regionGap g m k X) := h₁.neg.exp.sub h₂.neg.exp
  refine (fieldJet_mul_le (hj 0 (zeroIndex 2)).1 h₃ (zero_le_one.trans A.ref_one) 0).trans
    ((mul_le_mul hb ht zero_le zero_le).trans_eq ?_)
  rw [mul_comm,← mul_assoc (8*2^8:ℝ),ENNReal.ofReal_mul' (zero_le_one.trans A.ref_one)]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
