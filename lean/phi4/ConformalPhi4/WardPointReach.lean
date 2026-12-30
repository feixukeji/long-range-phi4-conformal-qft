import ConformalPhi4.WardInitialIterate
import ConformalPhi4.Abstract.Contact

/-! Uniform conversion of the coarse distance gain to the radial
weight, including the finite prefix before the source is centered. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Volume EndPoint Classical
set_option maxHeartbeats 1300000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m R M : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk} {r n : ℕ} {f : Test}
  {j : E3 → ℝ} {L : ℕ} {k : Family A}

open ConformalPhi4.Lattice
variable {x : R3} {y : Blk} {i : ℕ}

def anchorAt (L : ℕ) (y : Blk) : ℕ → Blk
  | 0 => y
  | i+1 => parentMark L (anchorAt L y i)

lemma anchor_step (L : ℕ) (y : Blk) (i : ℕ) :
    anchorAt L y (i+1) = parentMark L (anchorAt L y i) := rfl

lemma anchor_region (L : ℕ) (y : Blk) (i : ℕ) :
    regionAt L {y} i = {anchorAt L y i} := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [anchor_step,regionAt_succ,ih,nextRegion,cover,image_singleton,image_singleton]; rfl

lemma anchor_cube (ho : Odd L) {p : E3} (hp : p ∈ cube y.pos) (i : ℕ) :
    ((L:ℝ)^i)⁻¹ • p ∈ cube (anchorAt L y i).pos := by
  induction i with
  | zero => simpa [anchorAt]
  | succ i ih =>
    rw [anchor_step,pow_succ,mul_inv_rev,← smul_smul]
    exact shrink_cube ho _ ⟨_,ih,rfl⟩

lemma scaled_cube (ho : Odd L) {p : E3} (hp : (L:ℝ)^n • p ∈ cube y.pos) :
    p ∈ cube (anchorAt L y n).pos := by
  have hL : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  simpa only [inv_smul_smul₀ (pow_ne_zero n hL.ne')] using anchor_cube ho hp n

def clearance (L r : ℕ) (x : R3) (i : ℕ) :=
  max 0 (‖x‖ / (L:ℝ)^i / 2 - r - 2)

lemma region_pos (ho : Odd L) (hL : 3 ≤ L) {u : Blk}
    (hu : u ∈ regionAt L (blocks r) i) (a : Fin 3) : |(u.pos a:ℝ)| ≤ r := by
  have hb := (region_small ho hL r i).1 hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  have h : |z a| ≤ (r:ℤ) :=
    (mem_blocks.mp (mem_image_of_mem _ hz : Blk.mk 0 z ∈ blocks (r-i)) a).trans (by omega)
  exact_mod_cast h

theorem region_gap (ho : Odd L) (hL : 3 ≤ L) (hx : x.ofLp ∈ cube y.pos) (r i : ℕ) :
    clearance L r x i = 0 ∨
      BlockGap (regionAt L (blocks r) i) {anchorAt L y i} (clearance L r x i) := by
  unfold clearance
  by_cases h : ‖x‖ / (L:ℝ)^i / 2 - r - 2 ≤ 0
  · exact .inl (max_eq_left h)
  rw [max_eq_right (le_of_not_ge h)]
  right
  rintro u hu v hv
  rw [mem_singleton] at hv
  subst v
  let q := ((L:ℝ)^i)⁻¹ • x.ofLp
  have hq : ‖x‖ / (L:ℝ)^i ≤ 2*‖q‖ := by
    have hq' : ‖((L:ℝ)^i)⁻¹ • x‖ = ‖x‖ / (L:ℝ)^i := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_inv_mul]
    rw [← hq']; exact toLp_le q
  by_contra! hn
  have hq' : ‖q‖ ≤ ‖x‖ / (L:ℝ)^i / 2 - 1/2 := by
    refine (pi_norm_le_iff_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])).mpr fun a => ?_
    have hv := abs_le.mp (region_pos ho hL hu a)
    have ha := abs_lt.mp (hn a)
    have hp : |q a - ((anchorAt L y i).pos a:ℝ)| ≤ 1/2 :=
      mem_cube.mp (anchor_cube ho hx i) a
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [abs_le.mp hp]
  linarith

theorem cover_gap (ho : Odd L) (hL : 3 ≤ L) (hx : x.ofLp ∈ cube y.pos) (r i : ℕ) :
    clearance L r x (i+1) = 0 ∨ BlockGap (cover L (regionAt L (blocks r) i))
      (cover L {anchorAt L y i}) (clearance L r x (i+1)) := by
  rcases region_gap ho hL hx r (i+1) with h|h
  · exact Or.inl h
  rw [regionAt_succ,anchor_step] at h
  right
  intro u hu v hv
  rw [cover,image_singleton,mem_singleton] at hv
  subst v
  exact h _ (mem_image_of_mem (blockAtLayer 0) hu) (parentMark L (anchorAt L y i)) (mem_singleton_self _)

def reachPrice (r : ℕ) := (2:ℝ)^(((r:ℝ)+2)/2)

theorem reach_bound (hL : 1 ≤ L) (r i : ℕ) (x : R3) (k : ℕ) (hk : k ≤ i+1) :
    (2:ℝ)^(-clearance L r x k/2) ≤ reachPrice r * Abstract.reach L ‖x‖ i := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have h := le_max_right (0:ℝ) (‖x‖ / (L:ℝ)^k / 2 - r - 2)
  have ht : ‖x‖ / (L:ℝ)^i / L ≤ ‖x‖ / (L:ℝ)^k := by
    rw [div_div,← pow_succ]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_right₀ hl hk)
  have he : -(‖x‖/(L:ℝ)^i) / (8*L) = -(‖x‖/(L:ℝ)^i / L)/8 := by ring
  rw [reachPrice,Abstract.reach,← Real.rpow_add (by norm_num : (0:ℝ)<2),he]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  unfold clearance
  linarith [show 0 ≤ ‖x‖ / (L:ℝ)^k by positivity]

lemma anchor_touch (ho : Odd L) {u v : Blk} (he : u.lev = v.lev) (ht : Tch L u v) :
    Tch L (parentMark L u) (parentMark L v) := by
  have h := tch_mono (sub_up ho u) (sub_up ho v) ht
  unfold parentMark
  suffices u.lev = v.lev by
    have hv : (up (L := L) u).lev = (up (L := L) v).lev := by simp [up,he]
    generalize up (L := L) u = u' at h hv ⊢
    generalize up (L := L) v = v' at h hv ⊢
    cases u' with | mk a p =>
      cases v' with | mk b q =>
        change a = b at hv
        subst b
        exact (tch_same ho.pos 0 p q).mpr ((tch_same ho.pos a p q).mp h)
  exact he

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
