import ConformalPhi4.UV.Coupling.Fine
import ConformalPhi4.UV.Bulk.Window

/-! 接到实际一步的抽取输入。允许代价依赖大小截断，且在精度之前选取。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {C d : ℝ} {Z : Finset Blk} {K H : Family}

def Before (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (A : Family) :=
  SupportedOnPolymers P.L 1 (fun X => A X) ∧
  Bulk.output O I k = extractBackground P.L ε I.D.cov I.M.P (O.x k) A

lemma upMem (P : Plan N) {Z : Finset Blk} (hz : IsPoly P.L 1 Z) :
    ∀ x ∈ kids P.L Z, up (L := P.L) x ∈ Z :=
  fun _ hx => (mem_kids P.odd (i := 0) hz.2).mp hx

lemma before_exists (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ)
    (hi : Bulk.bounded O I) (he : P.A * ε ≤ 1) :
    ∃ K A : Family, (fun X => (K X).toFun) = Bulk.input O I k ∧ Before O I k A ∧
      ∀ Z (hz : IsPoly P.L 1 Z), (A Z).toFun =
        fun x => fine O I k K Z (shrinkField P.odd (scalingDimension ε) (upMem P hz) x) := by
  obtain ⟨K,hK⟩ := Bulk.represents O I k hi
  let w : Family := fun _ => Activity.const 0
  have hw : SupportedOnPolymers P.L 0 (fun X => w X) := fun _ _ _ => rfl
  have hv : globalFieldNorm P.L 0 0 O.S.rg.h P.κ (fun X => w X) ≠ ⊤ := by
    change globalFieldNorm _ _ _ _ _ (fun X (_ : Space X) => 0) ≠ ⊤
    simp [globalFieldNorm,polymerNorm,fieldNorm]
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (O.adm k).support
  have ha := (Bulk.input_bounds O I k hi he).1
  rw [← hK] at ha
  have hf := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) ha
  have hα : 0 ≤ fluctuationStrength P.L ε P.κ' :=
    mul_nonneg P.κ'p.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hΔ : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [O.S.sm.range.2]
  obtain ⟨T⟩ := (Bulk.estimate O I).stepLine P.κp.le hα P.odd hΔ O.S.pos O.hpos
    (O.coupling6 he k) hs hw hf hv (y := FSp.Δ₀) (fun _ _ _ => rfl)
  refine ⟨perturb K w 0,T.J 0,?_,⟨T.support 0,(Bulk.line_zero T hK hs hw).symm⟩,?_⟩
  · rw [← hK]
    funext X φ
    change K X φ + (0:ℂ) • w X φ = K X φ
    rw [zero_smul,add_zero]
  intro Z hz
  funext φ
  exact (congrFun (congrFun (T.formula 0) Z) φ).trans
    (fluctuationFor_onFine (M := I.M) P.odd hz _ T.localP φ)

lemma four_reg (O : Orbit P ε) (hz : IsPoly P.L 1 Z) (φ : Space Z) :
    largeReg (4*P.κ) (shrinkField P.odd (scalingDimension ε) (upMem P hz) φ) ≤
      largeReg P.κ φ := by
  have hre : (P.L:ℝ)^(1-2*scalingDimension ε) ≤ (P.L:ℝ)^(-(2/5):ℝ) :=
    Real.rpow_le_rpow_of_exponent_le P.L1.le (by unfold scalingDimension; linarith [O.S.sm.range.2])
  have h : 2*(2*P.κ) * (P.L:ℝ)^(1-2*scalingDimension ε) ≤ P.κ := by
    have ha : 4 * (P.L:ℝ)^(1-2*scalingDimension ε) ≤ 1 := by linarith [P.reg]
    nlinarith [P.κp]
  rw [show 4*P.κ = 2*(2*P.κ) by ring]
  exact reg_shrink_le P.odd (mul_nonneg zero_le_two P.κp.le) h (upMem P hz)
    (kids_level P.odd (i := 0) hz.2) hz.2 φ

def QComparison (O : Orbit P ε) (J : O.S.rg.Shell) :=
  ∀ d > (0:ℝ), ∀ᶠ k in atTop, QGap O J k d

def BlockedComparison (O : Orbit P ε) (J : O.S.rg.Shell) :=
  ∀ n : ℕ, ∃ b ≥ (0:ℝ), ∀ d > (0:ℝ), ∀ᶠ k in atTop, ∃ A B : Family,
    Before O (O.J k) k A ∧ Before O J k B ∧ ∀ Z, IsPoly P.L 1 Z → Z.card ≤ n →
      ∀ φ : Space Z, JetPair O.S.rg.h d (b * largeReg P.κ φ) φ (A Z) (B Z)

theorem blocked (hw : Wide O C) (he : P.A * ε < 1) (ht : O.Ten) (hb : Higher O)
    (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) (hq : QComparison O J) :
    BlockedComparison O J := by
  intro n
  refine ⟨fineCost O n C,fineCost_nn ..,fun δ hδ => ?_⟩
  let d := min (δ/2) (1/2)
  have hd : 0 < d := lt_min (half_pos hδ) (by norm_num)
  filter_upwards [hq _ hd,cells hw he hj hg hd (min_le_right ..),eventually_gt_atTop 0,
    (defectBound_zero O J (fineSize P.L n)).eventually_le_const (half_pos hδ)] with k hQ hc hk hD
  have hcov := hj.covariance hg hk.ne'
  have h₁ : Bulk.bounded O (O.J k) := ⟨_,hcov.C_le true⟩
  have h₂ : Bulk.bounded O J := ⟨_,hcov.C_le false⟩
  obtain ⟨K,A,hK,hA,ha⟩ := before_exists O (O.J k) k h₁ he.le
  obtain ⟨H,B,hH,hB,hb'⟩ := before_exists O J k h₂ he.le
  have hr : Ready O J k C d K H := ⟨hw,he.le,ht,h₁,h₂,hK,hH,hQ,hc,hd.le⟩
  refine ⟨A,B,hA,hB,fun Z hz hn φ => ?_⟩
  rw [ha Z hz,hb' Z hz]
  have hΔ : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [O.S.sm.range.2]
  have hs := JetPair.shrink (x := φ) P.odd hΔ (upMem P hz)
    (hr.fine_pair hb hj hg hk.ne' hz hn _)
  exact (hs.relax ((add_le_add (min_le_left ..) hD).trans_eq (add_halves δ))).mono hδ.le
    (mul_le_mul_of_nonneg_left (four_reg O hz φ) (fineCost_nn ..))

theorem BlockedComparison.norm (h : BlockedComparison O J) (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∃ A B : Family, Before O (O.J k) k A ∧ Before O J k B ∧
      ∀ Z, IsPoly P.L 1 Z → Z.card ≤ n →
        fieldNorm O.S.rg.h P.κ ((A Z).toFun - (B Z).toFun) ≤ ENNReal.ofReal δ := by
  obtain ⟨b,hb,H⟩ := h n
  have hp : 0 < b+1 := by positivity
  filter_upwards [H _ (div_pos hd hp)] with k hk
  obtain ⟨A,B,hA,hB,ha⟩ := hk
  refine ⟨A,B,hA,hB,fun Z hz hn =>
    (JetPair.norm hb (div_pos hd hp).le (ha Z hz hn)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [← mul_div_assoc,div_le_iff₀ hp]
  nlinarith

end
end ConformalPhi4.Flow.FC.UV.Coupling
