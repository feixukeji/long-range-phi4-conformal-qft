import ConformalPhi4.WardSecondAnchor

/-! Merge fees for a moving source and a centered point. The price of
the unit now permits all eight blocks. -/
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
variable {U : PairPlan P} {K T J R : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
open PairPlan (component)
open Joint
variable {δ : ℝ} {p : E3 → ℝ} (hy : y.lev = 0) (hp : Ward1.BC p)
  (ht : mass p ≤ T) (hd : δ = 0 ∨ BlockGap (cover P.L {y}) (cover P.L {Δ₀}) δ)
  (M : MergeMap A g m n p y Δ₀ (U.cost T * (2:ℝ)^(-δ/2)))
  {a₀ : ℝ} (Z : MergeMap A g m n 0 y Δ₀ a₀)
  (hu : U.Ready D ε) (H : A.Critical g m)

def mobileMergePrice (U : PairPlan P) (T : ℝ) :=
  let q := sourcePrice N.K₁ T
  max (U.cost T) (max (U.noisePrice * Real.sqrt q * T * mobileCap P)
    (U.noisePrice * q * T^2 * mobileCap P))

lemma mobileMergePrice_pos (U : PairPlan P) (T : ℝ) : 0 < mobileMergePrice U T :=
  (U.cost_pos T).trans_le (le_max_left _ _)

lemma mobile_merge_prices {s : ℝ} (U : PairPlan P) (hs' : 0 ≤ s) (hm : mass p ≤ T*s) :
    let q := sourcePrice N.K₁ T
    let W := mobileMergePrice U T
    U.cost T ≤ W ∧ U.noisePrice * (Real.sqrt q * mass p) ≤ W*s ∧
    U.noisePrice * (Real.sqrt q * mass p) * mobileCap P ≤ W*s ∧
    U.noisePrice * (q * mass p^2) * mobileCap P ≤ W*s^2 := by
  intro q W
  have ht' : 0 ≤ mass p := integral_nonneg fun _ => abs_nonneg _
  have hn := U.noise_pos
  have hq : 0 < q := mul_pos (Real.exp_pos _) N.kp
  have hu' := mobile_one P
  have hu'' : 0 ≤ mobileCap P := by linarith
  have hw : U.noisePrice * Real.sqrt q * T * mobileCap P ≤ W :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hw' : U.noisePrice * q * T^2 * mobileCap P ≤ W :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hl : U.noisePrice * (Real.sqrt q * mass p) * mobileCap P ≤ W*s := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hw hs')
    calc
      _ ≤ U.noisePrice * (Real.sqrt q * (T*s)) * mobileCap P := by gcongr
      _ = _ := by ring
  refine ⟨le_max_left _ _,(le_mul_of_one_le_right (by positivity) hu').trans hl,hl,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hw' (sq_nonneg _))
  calc
    _ ≤ U.noisePrice * (q * (T*s)^2) * mobileCap P := by gcongr
    _ = _ := by ring


include H hu hy hp ht hd in
theorem mobile_merge {s : ℝ} (hs' : 0 ≤ s) (hm : mass p ≤ T*s)
    (d c : ℝ) (z u : RealAt A y) (v : A.RealV) (hz : Anchored.even z.val = z.val)
    (hz' : Anchored.size z.val ≤ mobileCap P) (hv : Parity A (PairPlan.sign odd) v.val.val) :
    ∃ r : A.RealV, r.val.val = (PairPlan.increment M Z c z.val u.val v.val).val ∧
    Charges odd s (mobileMergePrice U T * (2:ℝ)^(-δ/2) * Anchored.size v.val) d c
      (Anchored.size u.val) (Anchored.size (Anchored.even u.val)) r := by
  obtain ⟨r,hr⟩ := second_increment hy hp ht M Z hu H c z u v
  refine ⟨r,hr,?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mobile_merge_prices U hs' hm
  have hz₀ : Parity A 1 z.val.val := by
    have he : Anchored.even z.val = z.val := hz
    exact he ▸ NoiseMap.parity_even z.val
  have hv' := apply_nonneg Anchored.size v.val
  have hb := apply_nonneg Anchored.size u.val
  have he := apply_nonneg Anchored.size (Anchored.even u.val)
  have hn := U.noise_pos
  have hq : 0 < sourcePrice N.K₁ T := mul_pos (Real.exp_pos _) N.kp
  have ht' : 0 ≤ mass p := integral_nonneg fun _ => abs_nonneg _
  have hW := mobileMergePrice_pos U T
  have h₃' := (mul_le_mul_of_nonneg_left hz' (show 0 ≤ U.noisePrice *
    (Real.sqrt (sourcePrice N.K₁ T) * mass p) by positivity)).trans h₃
  have h₄' := (mul_le_mul_of_nonneg_left hz' (show 0 ≤ U.noisePrice *
    (sourcePrice N.K₁ T * mass p^2) by positivity)).trans h₄
  let D' := (2:ℝ)^(-δ/2)
  have hD : 0 ≤ D' := by unfold D'; positivity
  have hlin {f w z : ℝ} (hf : f ≤ mobileMergePrice U T * w) (hz : 0 ≤ z) :
      f * D' * z * Anchored.size v.val ≤ mobileMergePrice U T * D' * Anchored.size v.val * (w*z) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf hD) hz) hv').trans_eq (by ring)
  have hbase {z : ℝ} (hz : 0 ≤ z) :
      U.cost T * D' * z * Anchored.size v.val ≤ mobileMergePrice U T * D' * Anchored.size v.val * z :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ hD) hz) hv').trans_eq (by ring)
  have hunit {f w : ℝ} (hf : f * Anchored.size z.val ≤ mobileMergePrice U T * w) :
      |c| * (f * D' * Anchored.size z.val * Anchored.size v.val) ≤
        mobileMergePrice U T * D' * Anchored.size v.val * (w*|c|) :=
    le_trans (le_of_eq (by ring)) (hlin hf (abs_nonneg c))
  constructor
  · rw [component_reanchor hr]
    apply (hu.increment_same H hy rfl hp ht hd M Z odd c _ _ _ hz₀ hv).trans
    exact add_le_add (add_le_add ((hbase he).trans (le_add_of_nonneg_left (by positivity)))
      (hlin h₂ hb)) (hunit h₄')
  · rw [component_reanchor hr]
    apply (hu.increment_cross H hy rfl hp ht hd M Z odd c z.val u.val v.val).trans
    exact add_le_add (hbase hb) (hunit h₃')

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
