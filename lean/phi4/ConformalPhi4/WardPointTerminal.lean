import ConformalPhi4.WardFillVector
import ConformalPhi4.WardPointReach

/-! At zero field the initial larger regulator causes no loss.
The terminal connected cost sees only the even source component. -/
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
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable (hε : Small P ε) (hl : Limits A g m)
variable (hx : x.lev = 0) (hy : y.lev = 0)
variable {B₀ : Finset Blk}
open Extraction

def endpointPair (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (u v : Data A) :=
  ∑' Y, ∑' X, if Apart (Tch P.L) Y X then
    v Y 0 * u X 0 * hole A g m k (Y ∪ X) else 0

lemma endpointPair_eq (k : ℕ) (u : A.V x) (v : A.V y) :
    endpointPair A g m k u.val v.val = separate A g m k u v :=
  (separate_eq _ _ _ u v).symm

lemma terminal_lift {B₀ : Finset Blk} {a : ℝ} {w : Data A}
    (hw : AtMark A 0 B₀ w) (hx : x ∈ B₀) (hr : RealData w) (ha : 0 ≤ a)
    (hb : Volume.star A 0 0 w ≤ ENNReal.ofReal a) :
    ∃ u : RealAt A x, (∀ X, u.val.val X 0 = w X 0) ∧ Anchored.size u.val ≤ a := by
  let v : Data A := fun X _ => w X 0
  have hf : large A 0 0 P.κ v ≤ ENNReal.ofReal a := by
    refine le_trans ?_ hb
    unfold large Volume.star globalFieldNorm globalZeroNorm
    apply polymerNorm_mono_poly
    intro X _
    refine iSup_le fun φ => ?_
    have hreg : 1 ≤ largeReg P.κ φ := Real.one_le_exp (mul_nonneg P.κp.le
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))
    have he := ENNReal.ofReal_le_ofReal hreg
    rw [ENNReal.ofReal_one] at he
    exact (ENNReal.div_le_of_le_mul (by
      exact ((fieldJet_const_le φ A.S.rg.h (w X 0)).trans (value_le_zero _ _)).trans
        (le_mul_of_one_le_right zero_le he)))
  have ht : Volume.star A 0 0 v ≤ ENNReal.ofReal a := by
    refine le_trans ?_ hb
    unfold Volume.star globalZeroNorm
    apply polymerNorm_mono_poly
    exact fun X _ => (fieldJet_const_le 0 A.S.rg.t (w X 0)).trans (value_le_zero _ _)
  let u : A.V x := ⟨v,fun X h _ => hw.1 X h 0,fun X h _ => hw.2.1 X (fun t => h (t hx)) 0,
    fun X => Regular.const _,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht⟩
  refine ⟨⟨u,fun X _ => hr X 0⟩,fun _ => rfl,(ENNReal.ofReal_le_ofReal_iff ha).mp ?_⟩
  rw [Anchored.size_eq]; exact hf

variable (hm : ModeReady P ε)
include H hε hl hx hy hm in
theorem endpoint_cost (k : ℕ) (hd : d = 0 ∨ BlockGap {x} {y} d)
    (u : RealAt A x) (v : RealAt A y) :
    |(endpointPair A g m k u.val.val v.val.val).re -
      readReal g m k u * readReal g m k v| ≤
      4 * (2:ℝ)^(-d/2) * Anchored.size u.val * Anchored.size v.val := by
  rw [endpointPair_eq]
  exact next_connected H hε hl hx hy hm k hd u v

include H hε hl hx hy hm in
theorem endpoint_prefix (k : ℕ) {B₀ : Finset Blk} (hd : d = 0 ∨ BlockGap B₀ {y} d)
    {w : Data A} (hw : AtMark A 0 B₀ w) (hx' : x ∈ B₀) (hr : RealData w) {a : ℝ} (ha : 0 ≤ a)
    (hb : Volume.star A 0 0 w ≤ ENNReal.ofReal a) (v : RealAt A y) :
    |(endpointPair A g m k w v.val.val).re -
      (terminal A g m k w).re * readReal g m k v| ≤
      4 * (2:ℝ)^(-d/2) * a * Anchored.size v.val := by
  have hd' : d = 0 ∨ BlockGap {x} {y} d :=
    hd.imp_right fun h z hz => h z ((singleton_subset_iff.mpr hx') hz)
  obtain ⟨u,hu,hs⟩ := terminal_lift hw hx' hr ha hb
  have h := endpoint_cost H hε hl hx hy hm k hd' u v
  simp only [endpointPair,readReal,terminal,terminalSum,hu] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
    (apply_nonneg _ _))

include H hε hl hy hm in
theorem endpoint_tail (k : ℕ) (hd : d = 0 ∨ BlockGap {Δ₀} {y} d)
    (u : A.RealV) (v : RealAt A y) :
    |(endpointPair A g m k u.val.val v.val.val).re -
      readReal g m k u * readReal g m k v| ≤
      4 * (2:ℝ)^(-d/2) * Anchored.size (A.realEven u).val * Anchored.size v.val := by
  have he (X) : (A.realEven u).val.val X 0 = u.val.val X 0 := by
    rw [realEven_apply,NoiseMap.even_value,neg_zero]; ring
  have h := endpoint_cost H hε hl rfl hy hm k hd (A.realEven u) v
  simp only [endpointPair,readReal,terminal,terminalSum,he] at h
  exact h

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
