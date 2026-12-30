import ConformalPhi4.WardBareDerivative
import ConformalPhi4.WardWickRuns

/-! A polynomial times the bare density, on one prescribed polymer.
Its uniform cost uses weight one so that it can be collected at time zero. -/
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
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {a : ℝ} (hy : y.lev = 0)
  {u : RealAt A y} (hp : Parity A (PairPlan.sign odd) u.val.val) (hs : Spare u.val a)
open Wick
variable {X : Finset Blk}
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

def pin (A : D.Dynamics P ε) (X : Finset Blk) (w : BMS.Field A.S.rg.σ A.S.rg.hσ X → ℂ) :
    Data A := fun Y => if h : X = Y then h ▸ w else fun _ => 0

lemma pin_self (w : VX → ℂ) : pin A X w X = w := by rw [pin,dif_pos rfl]

lemma pin_off (w : VX → ℂ) {Y} (h : Y ≠ X) : pin A X w Y = fun _ => 0 := by
  rw [pin,dif_neg (Ne.symm h)]

lemma pin_cost (w : VX → ℂ) :
    Volume.large A 0 1 P.κ (pin A X w) ≤ polymerWeight P.L 1 X * fieldNorm A.S.rg.h P.κ w := by
  let q := fun Y => fieldNorm A.S.rg.h P.κ (pin A X w Y)
  refine iSup_le fun y => ?_
  let I := {Y : Finset Blk // IsPoly P.L 0 Y ∧ y.val ∈ Y}
  let t (Y : I) := polymerWeight P.L 1 Y.val * q Y.val
  have hn (Y : I) (hne : Y.val ≠ X) : t Y = 0 := by
    simp only [t,q,pin_off _ hne]; simp [fieldNorm]
  change ∑' Y : I, t Y ≤ _
  by_cases h : IsPoly P.L 0 X ∧ y.val ∈ X
  · let z : I := ⟨X,h⟩
    rw [tsum_eq_single z (fun Y hy => hn Y fun he => hy (Subtype.ext he))]
    change polymerWeight P.L 1 X * fieldNorm A.S.rg.h P.κ (pin A X w X) ≤ _
    rw [pin_self]
  · have ht (Y : I) : t Y = 0 := hn Y fun he => h (he ▸ Y.property)
    simp [ht]

lemma pin_vector (hX : IsPoly P.L 0 X) (hx : y ∈ X) (w : VX → ℂ)
    (hw : Regular w) (hr : ∀ φ, conj (w φ) = w φ) {s : ℂ} (hp : ∀ φ, w (-φ) = s * w φ)
    (ha : 0 ≤ a) (hb : Volume.large A 0 1 P.κ (pin A X w) ≤ ENNReal.ofReal a)
    (hm : ModeReady P ε) :
    ∃ v : RealAt A y, v.val.val = pin A X w ∧ Parity A s v.val.val ∧ Spare v.val a := by
  have ho : AtMark A 0 X (pin A X w) := by
    refine ⟨fun Y hy φ => ?_,fun Y hy φ => ?_,fun Y => ?_⟩
    · rw [pin_off w (Y := Y) (fun e => hy (e.symm ▸ hX))]
    · rw [pin_off w (Y := Y) (fun e => hy (e.symm ▸ subset_rfl))]
    · by_cases he : Y = X
      · subst Y; rw [pin_self]; exact hw
      rw [pin_off _ he]; exact Regular.const _
  have h₁ : RealData (pin A X w) := by
    intro Y φ
    by_cases he : Y = X
    · subst Y; rw [pin_self]; exact hr _
    rw [pin_off _ he]; exact map_zero _
  have h₂ : Parity A s (pin A X w) := by
    intro Y φ
    by_cases he : Y = X
    · subst Y; rw [pin_self]; exact hp _
    rw [pin_off _ he,mul_zero]
  have hf : Volume.large A 0 0 P.κ (pin A X w) ≤ ENNReal.ofReal a := by
    refine le_trans ?_ hb
    unfold Volume.large globalFieldNorm
    exact polymerNorm_weight_mono zero_le_one _
  obtain ⟨v,hv,_⟩ := real_vector ha ha ho hx h₁ hf ((PairPlan.mixed_le hm _).trans hf)
  exact ⟨v,hv,by rw [hv]; exact h₂,ha,by rw [hv]; exact hb⟩

def densityMark (A : D.Dynamics P ε) (g m : ℝ) (X : Finset Blk)
    (u : BMS.Field A.S.rg.σ A.S.rg.hσ X → ℂ) := fun φ =>
  u φ * Complex.exp (-potentialAt A g m 0 X φ)

def polyPrice (A : D.Dynamics P ε) (l p : ℕ) (b : ℝ≥0∞) :=
  (ENNReal.ofReal ((2:ℝ)^l * (P.L:ℝ)^(5*l)) *
    (ENNReal.ofReal (growth P.c P.G p) * 2^l * b)).toReal

include F in
theorem polynomial_input {q : ℝ≥0∞} {p : ℕ} (hX : IsPoly P.L 0 X) (hx : y ∈ X) (h₈ : X.card ≤ 8)
    (u : VX → ℂ) (hr : Regular u) (hu : ∀ φ, conj (u φ) = u φ) {s : ℂ}
    (hp : ∀ φ, u (-φ) = s * u φ) (hn : p ≤ 9) (hq : q ≠ ⊤)
    (hb : Budget A.S.rg.h p u q) :
    ∃ v : RealAt A y, v.val.val = pin A X (densityMark A g m X u) ∧
      Parity A s v.val.val ∧ Spare v.val (polyPrice A X.card p q) := by
  let W := potentialAt A g m 0 X
  let tr := A.trace_bound hX.2
  have hr' : Regular W := tr.potential_regular MeasurableSet.univ _ _ _
  have hV := (A.local_est.stability _ _ hX.2 (blockRegion X) (region_meas _)
    (Set.Subset.refl _) _ _ (F.critical.couplings F.small.1.1 0)).1
  rw [potential_full] at hV
  have hj := fieldNorm_le_of_jet (power_stable_reg A.local_est P.κp.le A.S.pos hX h₈ P.cp hn
    hr hr' hV hb)
  refine pin_vector (a := polyPrice A X.card p q) hX hx (densityMark A g m X u)
    (hr.mul hr'.neg.exp) ?_ ?_ ENNReal.toReal_nonneg ?_ F.small
  · intro φ
    have ha := A.input_real g m 0
    simp only [densityMark,hu,map_mul,← Complex.exp_conj,map_neg,potentialAt,
      potential_real (Complex.conj_eq_iff_im.mpr ha.1) (Complex.conj_eq_iff_im.mpr ha.2.1)]
  · intro φ
    simp only [densityMark,hp,potentialAt,potential_neg MeasurableSet.univ,mul_assoc]
  · refine (pin_cost _).trans ((mul_le_mul_of_nonneg_left hj zero_le).trans_eq ?_)
    rw [polyPrice,ENNReal.ofReal_toReal (by finiteness)]
    simp [polymerWeight]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
