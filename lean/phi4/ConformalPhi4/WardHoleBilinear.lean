import ConformalPhi4.WardHoleConnected
import ConformalPhi4.WardHoleMask

/-! Absolute convergence and bilinearity of the separated terminal term. -/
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

def sectionValue (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (u : A.V x) (Y : Finset Blk) :=
  ∑' X, u.val X 0 * separatedWeight A g m k Y X

def separate (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (u : A.V x) (v : A.V y) :=
  ∑' Y, v.val Y 0 * sectionValue A g m k u Y

lemma separate_eq (g m : ℝ) (k : ℕ) (u : A.V x) (v : A.V y) :
    separate A g m k u v =
    ∑' Y, ∑' X, if Apart (Tch P.L) Y X then
      v.val Y 0 * u.val X 0 * hole A g m k (Y ∪ X) else 0 := by
  unfold separate sectionValue
  refine tsum_congr fun Y => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun X => ?_
  unfold separatedWeight
  split <;> simp [mul_assoc]

include H hε hl hx in
lemma section_absolute (k : ℕ) (u : A.V x) (hY : Level Y) :
    Summable (fun X => u.val X 0 * separatedWeight A g m k Y X) ∧
    ‖sectionValue A g m k u Y‖ ≤ 2^Y.card * Anchored.starNorm u := by
  have hs := weight_sum hx u zero_le_two ((by norm_num : (2:ℝ) ≤ 8).trans (eight P))
  have hb (X) : ‖u.val X 0 * separatedWeight A g m k Y X‖ ≤ (2:ℝ)^Y.card * weightAt 2 u X := by
    by_cases hX : u.val X 0 = 0
    · simp [weightAt,hX]
    rw [weightAt,← mul_assoc,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (separated_bound H hε hl k hY (anchored_zero u hX).1.2) (norm_nonneg _)
  have hq := hs.1.mul_left ((2:ℝ)^Y.card)
  have hi := Summable.of_norm_bounded hq hb
  refine ⟨hi,(norm_tsum_le_tsum_norm hi.norm).trans ((hi.norm.tsum_le_tsum hb hq).trans ?_)⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hs.2 (by positivity)

include H hε hl hx hy in
theorem separate_absolute (k : ℕ) (u : A.V x) (v : A.V y) :
    Summable (fun Y => v.val Y 0 * sectionValue A g m k u Y) ∧
    ‖separate A g m k u v‖ ≤ Anchored.starNorm u * Anchored.starNorm v := by
  have hs := weight_sum hy v zero_le_two ((by norm_num : (2:ℝ) ≤ 8).trans (eight P))
  have hb (Y) : ‖v.val Y 0 * sectionValue A g m k u Y‖ ≤ Anchored.starNorm u * weightAt 2 v Y := by
    by_cases hY : v.val Y 0 = 0
    · simp [weightAt,hY]
    rw [weightAt,← mul_assoc,mul_comm (Anchored.starNorm u),norm_mul,mul_comm ‖v.val Y 0‖]
    exact mul_le_mul_of_nonneg_right
      (section_absolute H hε hl hx k u (anchored_zero v hY).1.2).2 (norm_nonneg _)
  have hq := hs.1.mul_left (Anchored.starNorm u)
  have hi := Summable.of_norm_bounded hq hb
  refine ⟨hi,(norm_tsum_le_tsum_norm hi.norm).trans ((hi.norm.tsum_le_tsum hb hq).trans ?_)⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hs.2 (apply_nonneg _ _)

include H hε hl hx hy in
lemma separate_add (k : ℕ) (u u' : A.V x) (v v' : A.V y) :
    separate A g m k (u+u') v = separate A g m k u v + separate A g m k u' v ∧
    separate A g m k u (v+v') = separate A g m k u v + separate A g m k u v' := by
  have hs (a : A.V x) (b : A.V y) := (separate_absolute H hε hl hx hy k a b).1
  unfold separate
  constructor
  · rw [← (hs u v).tsum_add (hs u' v)]
    refine tsum_congr fun Y => ?_
    by_cases hY : v.val Y 0 = 0
    · simp [hY]
    rw [← mul_add]
    refine congrArg (_ * ·) ?_
    have hi (a : A.V x) := (section_absolute H hε hl hx k a (anchored_zero v hY).1.2).1
    simp only [sectionValue,Submodule.coe_add,Pi.add_apply,add_mul]
    exact (hi u).tsum_add (hi u')
  · rw [← (hs u v).tsum_add (hs u v')]
    exact tsum_congr fun Y => add_mul _ _ _

lemma separate_smul (g m : ℝ) (k : ℕ) (u : A.V x) (v : A.V y) (a : ℝ) :
    separate A g m k (a • u) v = a • separate A g m k u v ∧
    separate A g m k u (a • v) = a • separate A g m k u v := by
  have he (Y) : sectionValue A g m k (a • u) Y = (a:ℂ) * sectionValue A g m k u Y := by
    simp only [sectionValue,Submodule.coe_smul_of_tower,Pi.smul_apply,Complex.real_smul,mul_assoc,
      tsum_mul_left]
  unfold separate
  simp only [he,Submodule.coe_smul_of_tower,Pi.smul_apply,Complex.real_smul,mul_assoc,
    mul_left_comm (v.val _ 0) (a:ℂ),tsum_mul_left,and_self]

def pairMap (H : A.Critical g m) (hε : Small P ε) (hl : Limits A g m)
    (hx : x.lev = 0) (hy : y.lev = 0) (k : ℕ) : A.V x →ₗ[ℝ] A.V y →ₗ[ℝ] ℂ where
  toFun u := { toFun := fun v => separate A g m k u v
               map_add' := fun v v' => (separate_add H hε hl hx hy k u u v v').2
               map_smul' := fun a v => (separate_smul (g := g) (m := m) k u v a).2 }
  map_add' u u' := LinearMap.ext fun v => (separate_add H hε hl hx hy k u u' v v).1
  map_smul' a u := LinearMap.ext fun v => (separate_smul (g := g) (m := m) k u v a).1

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
