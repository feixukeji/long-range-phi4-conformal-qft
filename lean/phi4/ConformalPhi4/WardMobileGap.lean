import ConformalPhi4.WardMobileWidth
import ConformalPhi4.WardCenterSpace

/-! Distances from a translated finite source to the fixed central block. -/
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

open Dynamics FSp
variable (hX : IsPoly P.L 0 X) (hx : y ∈ X) (hB : X.card ≤ r)
variable (hp : x.ofLp ∈ cube y.pos)

include hX hx hB hp in
theorem mobile_gap (i : ℕ) :
    clearance P.L (2*r) x i = 0 ∨
      BlockGap (regionAt P.L X i) {Δ₀} (clearance P.L (2*r) x i) := by
  unfold clearance
  by_cases h : ‖x‖ / (P.L:ℝ)^i / 2 - ((2*r:ℕ):ℝ) - 2 ≤ 0
  · exact .inl (max_eq_left h)
  rw [max_eq_right (le_of_not_ge h)]
  right
  intro u hu v hv
  rw [mem_singleton] at hv
  subst v
  let q := ((P.L:ℝ)^i)⁻¹ • x.ofLp
  have hq : ‖x‖ / (P.L:ℝ)^i ≤ 2*‖q‖ := by
    have hq' : ‖((P.L:ℝ)^i)⁻¹ • x‖ = ‖x‖ / (P.L:ℝ)^i := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_inv_mul]
    rw [← hq']; exact toLp_le q
  obtain ⟨hr,hy,hn⟩ := along_region hX hx hB i
  by_contra! hd
  have hq' : ‖q‖ ≤ ‖x‖ / (P.L:ℝ)^i / 2 - 1/2 := by
    refine (pi_norm_le_iff_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2*r)])).mpr fun a => ?_
    have ha := abs_lt.mp (hd a)
    have hb := abs_le.mp (polymer_diameter P.odd.pos hr hu hy a)
    have hc : |q a - ((anchorAt P.L y i).pos a:ℝ)| ≤ 1/2 :=
      mem_cube.mp (anchor_cube P.odd hp i) a
    have h₁ : ((regionAt P.L X i).card:ℝ) ≤ r := by exact_mod_cast hn
    have h₂ : (Δ₀.pos a:ℝ) = 0 := by simp [Δ₀]
    have h₃ : ((2*r:ℕ):ℝ) = 2*r := by push_cast <;> rfl
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [abs_le.mp hc]
  linarith

include hX hx hB hp in
theorem mobile_cover_gap (i : ℕ) :
    clearance P.L (2*r) x (i+1) = 0 ∨
      BlockGap (cover P.L (regionAt P.L X i)) (cover P.L {Δ₀})
        (clearance P.L (2*r) x (i+1)) := by
  rcases mobile_gap hX hx hB hp (i+1) with h|h
  · exact Or.inl h
  rw [regionAt_succ] at h
  right
  intro u hu v hv
  rw [cover,image_singleton,mem_singleton] at hv
  subst v
  exact h _ (mem_image_of_mem (blockAtLayer 0) hu) (parentMark P.L Δ₀)
    (mem_singleton.mpr (parent_origin P))

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
