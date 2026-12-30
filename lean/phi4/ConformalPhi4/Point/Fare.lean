import ConformalPhi4.Point.Payment
import ConformalPhi4.Point.Stage

/-! 单点的费用只需一种幂律。普通点取 Δ，移动点差分取
Δ+1−2η，并在系数中保留移动距离的幂。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {n l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}

variable {R M : ℝ} {k : ℕ} {x w : E3} {z : Blk} {sites : Set Blk}

def fund (P : Plan N) (a M : ℝ) (k : ℕ) := M * ((P.L:ℝ)^(-a))^k
def fare (r : ℕ) (a M R : ℝ) := absorbCap r * M * R^(-a)

lemma fund_pos (P : Plan N) (a : ℝ) (hM : 0 < M) (k : ℕ) : 0 < fund P a M k :=
  mul_pos hM (pow_pos (Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _) _)
lemma fare_pos (r : ℕ) (a : ℝ) (hM : 0 < M) (hR : 0 < R) : 0 < fare r a M R :=
  mul_pos (mul_pos (absorb_pos _) hM) (Real.rpow_pos_of_pos hR _)

def Away (P : Plan N) (R : ℝ) (k : ℕ) (x : E3) (sites : Set Blk) :=
  ∀ y ∈ sites, ∃ w ∈ cube y.pos,
    ratio P R k ≤ 2 * ‖euclid (location P x k) - euclid w‖

lemma Away.step (ha : Away P R k x sites) :
    Away P R (k+1) x (parentMark P.L '' sites) := by
  rintro y ⟨z,hz,rfl⟩
  obtain ⟨w,hw,h⟩ := ha z hz
  refine ⟨(P.L:ℝ)⁻¹ • w,shrink_cube P.odd z ⟨_,hw,rfl⟩,?_⟩
  rw [location,map_smul,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    mul_left_comm,ratio,pow_succ,← div_div,div_eq_inv_mul _ (P.L:ℝ)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma cube_estimate (hx : x ∈ cube y.pos) (hw : w ∈ cube z.pos)
    (h : ∀ j, |(y.pos j : ℝ)-z.pos j| ≤ a) (ha : 0 ≤ a) :
    ‖euclid x - euclid w‖ ≤ 2 * (a+1) := by
  rw [← map_sub]
  refine (toLp_le _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ a+1)).mpr fun j => ?_) zero_le_two)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [abs_le.mp (mem_cube.mp hx j),abs_le.mp (mem_cube.mp hw j),abs_le.mp (h j)]

lemma Away.bound (ha : Away P R k x sites) (hx : location P x k ∈ cube y.pos)
    (hz : z ∈ sites) : ratio P R k ≤ 6 * (separation y z + 2) := by
  obtain ⟨w,hw,h⟩ := ha z hz
  have hh := cube_estimate hx hw (fun j => sep_le j _ _) (by linarith [sep_nn y z])
  linarith [sep_nn y z]

lemma fund_eq (P : Plan N) (a M : ℝ) (hR : 0 < R) (k : ℕ) :
    fund P a M k = M * R^(-a) * ratio P R k ^ a := by
  have hp := zero_lt_one.trans P.L1
  rw [fund,ratio,Real.div_rpow hR.le (pow_pos hp _).le,
    ← Real.rpow_mul_natCast hp.le,neg_mul,Real.rpow_neg hp.le,mul_comm a,
    Real.rpow_natCast_mul hp.le,Real.rpow_neg hR.le]
  have := Real.rpow_pos_of_pos hR a
  field_simp

lemma fund_bound (hM : 0 < M) (hR : 0 < R) (h₁ : 1/2 ≤ a) (h₂ : a ≤ 2)
    (ha : Away P R k x sites) (hx : location P x k ∈ cube y.pos) (hz : z ∈ sites) :
    fund P a M k ≤ fare r a M R * installment (ratio P R k) * stretch r (separation y z) := by
  rw [fund_eq P a M hR]
  exact (mul_le_mul_of_nonneg_left
    (absorb_scale r (ratio_pos P hR k) (sep_nn _ _) (ha.bound hx hz) h₁ h₂)
    (by positivity : 0 ≤ M * R ^ (-a))).trans_eq (by unfold fare; ring)

lemma noScalar {k : ℕ} {w v : Sequence} {a b : ℝ} {c : Prop}
    (h : Deduction A g m k y a b w v False) :
    Deduction A g m k y a b w v c := by
  obtain ⟨S,d,f,h₁,h₂,h₃⟩ := h
  refine ⟨S,d,f,h₁,fun X hx => ?_,h₃⟩
  cases h₂ X hx with
  | unit h => exact h.elim
  | field B p s l z hs hr hb e => exact .field B p s l z hs hr hb e

end
end ConformalPhi4.Point
