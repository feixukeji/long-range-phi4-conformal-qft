import ConformalPhi4.WardPieces
import ConformalPhi4.WardHoleJoin

/-! The genuine merger and the sourced change of the unit merger,
charged at the input scale. -/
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
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
open PairPlan (component)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {odd : Bool} {w d a b e : ℝ}
open Joint
variable {δ : ℝ} {p : E3 → ℝ} (hy : y.lev = 0) (hp : Ward1.BC p)
  (ht : mass p ≤ T) (hd : δ = 0 ∨ BlockGap (cover P.L {Δ₀}) (cover P.L {y}) δ)
  (M : MergeMap A g m n p Δ₀ y (U.cost T * (2:ℝ)^(-δ/2)))
  {a₀ : ℝ} (Z : MergeMap A g m n 0 Δ₀ y a₀)

def mergePrice (U : PairPlan P) (T : ℝ) :=
  let q := sourcePrice N.K₁ T
  max (U.cost T) (max (U.noisePrice * Real.sqrt q * T * unitCap P)
    (U.noisePrice * q * T^2 * unitCap P))

lemma mergePrice_pos (U : PairPlan P) (T : ℝ) : 0 < mergePrice U T :=
  (U.cost_pos T).trans_le (le_max_left _ _)

lemma merger_prices {s : ℝ} (U : PairPlan P) (hs' : 0 ≤ s) (hm : mass p ≤ T*s) :
    let q := sourcePrice N.K₁ T
    let W := mergePrice U T
    U.cost T ≤ W ∧ U.noisePrice * (Real.sqrt q * mass p) ≤ W*s ∧
    U.noisePrice * (Real.sqrt q * mass p) * unitCap P ≤ W*s ∧
    U.noisePrice * (q * mass p^2) * unitCap P ≤ W*s^2 := by
  intro q W
  have ht' : 0 ≤ mass p := integral_nonneg fun _ => abs_nonneg _
  have hn := U.noise_pos
  have hq : 0 < q := mul_pos (Real.exp_pos _) N.kp
  have hu' := unitCap_big P
  have hu'' : 0 ≤ unitCap P := by linarith
  have hw : U.noisePrice * Real.sqrt q * T * unitCap P ≤ W :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hw' : U.noisePrice * q * T^2 * unitCap P ≤ W :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hl : U.noisePrice * (Real.sqrt q * mass p) * unitCap P ≤ W*s := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hw hs')
    calc
      _ ≤ U.noisePrice * (Real.sqrt q * (T*s)) * unitCap P := by gcongr
      _ = _ := by ring
  refine ⟨le_max_left _ _,(le_mul_of_one_le_right (by positivity) hu').trans hl,hl,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hw' (sq_nonneg _))
  calc
    _ ≤ U.noisePrice * (q * (T*s)^2) * unitCap P := by gcongr
    _ = _ := by ring

lemma component_move {x y : Blk} (he : x = y) (v : A.V x) :
    component odd (A.move he v) = A.move he (component odd v) := by
  subst y; rfl

def incrementR (H : A.Critical g m) (c : ℝ) (z u : A.RealV) (v : RealAt A y) :=
  joinReal H M u v + c • (joinReal H M z v - joinReal H Z z v)

lemma incrementR_val (H : A.Critical g m) (c : ℝ) (z u : A.RealV) (v : RealAt A y) :
    (incrementR M Z H c z u v).val =
      A.move (parent_origin P) (PairPlan.increment M Z c z.val u.val v.val) := by
  simp only [PairPlan.increment,PairPlan.difference,map_add,map_smul,map_sub]
  rfl

include hu hy hp ht hd in
theorem merge_charges (H : A.Critical g m) {s : ℝ} (hs' : 0 ≤ s) (hm : mass p ≤ T*s)
    (d c : ℝ) (z u : A.RealV) (v : RealAt A y) (hz : A.realEven z = z)
    (hz' : Anchored.size z.val ≤ unitCap P) (hv : Parity A (PairPlan.sign odd) v.val.val) :
    Charges odd s (mergePrice U T * (2:ℝ)^(-δ/2) * Anchored.size v.val) d c
      (Anchored.size u.val) (Anchored.size (A.realEven u).val) (incrementR M Z H c z u v) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := merger_prices U hs' hm
  have hz₀ : Parity A 1 z.val.val := by
    have he : Anchored.even z.val = z.val := congrArg Subtype.val hz
    exact he ▸ NoiseMap.parity_even z.val
  have hv' := apply_nonneg Anchored.size v.val
  have hb := apply_nonneg Anchored.size u.val
  have he := apply_nonneg Anchored.size (Anchored.even u.val)
  have hn := U.noise_pos
  have hq : 0 < sourcePrice N.K₁ T := mul_pos (Real.exp_pos _) N.kp
  have ht' : 0 ≤ mass p := integral_nonneg fun _ => abs_nonneg _
  have hW := mergePrice_pos U T
  have h₃' := (mul_le_mul_of_nonneg_left hz' (show 0 ≤ U.noisePrice *
    (Real.sqrt (sourcePrice N.K₁ T) * mass p) by positivity)).trans h₃
  have h₄' := (mul_le_mul_of_nonneg_left hz' (show 0 ≤ U.noisePrice *
    (sourcePrice N.K₁ T * mass p^2) by positivity)).trans h₄
  let D' := (2:ℝ)^(-δ/2)
  have hD : 0 ≤ D' := by unfold D'; positivity
  have hlin {f w z : ℝ} (hf : f ≤ mergePrice U T * w) (hz : 0 ≤ z) :
      f * D' * z * Anchored.size v.val ≤ mergePrice U T * D' * Anchored.size v.val * (w*z) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf hD) hz) hv').trans_eq (by ring)
  have hbase {z : ℝ} (hz : 0 ≤ z) :
      U.cost T * D' * z * Anchored.size v.val ≤ mergePrice U T * D' * Anchored.size v.val * z :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ hD) hz) hv').trans_eq (by ring)
  have hunit {f w : ℝ} (hf : f * Anchored.size z.val ≤ mergePrice U T * w) :
      |c| * (f * D' * Anchored.size z.val * Anchored.size v.val) ≤
        mergePrice U T * D' * Anchored.size v.val * (w*|c|) :=
    le_trans (le_of_eq (by ring)) (hlin hf (abs_nonneg c))
  constructor
  · simp only [incrementR_val,component_move,move_size,realEven_apply]
    apply (hu.increment_same H rfl hy hp ht hd M Z odd c _ _ _ hz₀ hv).trans
    exact add_le_add (add_le_add ((hbase he).trans (le_add_of_nonneg_left (by positivity)))
      (hlin h₂ hb)) (hunit h₄')
  · simp only [incrementR_val,component_move,move_size]
    apply (hu.increment_cross H rfl hy hp ht hd M Z odd c z.val u.val v.val).trans
    exact add_le_add (hbase hb) (hunit h₃')

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
