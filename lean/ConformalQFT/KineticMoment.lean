import ConformalQFT.Kinetic
import ConformalQFT.KineticMomentWalk
import ConformalQFT.KineticMomentWeights

/-! Absolute summability of the ferromagnetic coupling with the weight
needed for spin configurations of growth order `3/2`. -/

namespace ConformalQFT.Lattice
open MeasureTheory Set Filter Topology ConformalPhi4

open private weighted_walk_sum from ConformalQFT.Kinetic

/-- The walk moment costs `(n+1)^(3/4)`. Summing first in space therefore
requires only the strict inequality `3/4 < s` for the mixing weights. -/
theorem coupling_moment {s : ℝ} (hs : s ∈ Ioo (3/4:ℝ) 1) :
    Summable (fun z : Site => coupling s z * (1 + (distance z:ℝ))^(3/2:ℝ)) := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨a, ha, hm, hexp⟩ := exists_walk_weights hs'
  have ht := walk_weights_moment (by norm_num) hs.1 ha hm hexp
  let w (z : Site) := (1 + (distance z:ℝ))^(3/2:ℝ)
  have hw (z) : 0 ≤ w z := by unfold w; positivity
  let f (u : ℕ × Site) := a u.1 * (walk (u.1+1) u.2 * w u.2)
  have hp (u : ℕ × Site) : 0 ≤ f u :=
    mul_nonneg (ha _).le (mul_nonneg (walk_nonneg _ _) (hw _))
  have hf : Summable f := by
    refine (summable_prod_of_nonneg hp).mpr ⟨fun n =>
      (walk_moment (Nat.succ_pos n)).1.mul_left (a n), ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun z => hp (n,z))
      (fun n => ?_) (ht.mul_left 12)
    change (∑' z, a n * (walk (n+1) z * w z)) ≤ _
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (walk_moment (Nat.succ_pos n)).2 (ha n).le).trans_eq
      (mul_left_comm _ _ _)
  have hcol (z : Site) : HasSum (fun n : ℕ => f (n,z)) ((12^s * walk 0 z - kinetic s z) * w z) := by
    refine ((weighted_walk_sum hs' ha hm hexp z).mul_right (w z)).congr_fun fun n => ?_
    exact (mul_assoc _ _ _).symm
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) hf.prod_symm.prod
  · refine mul_nonneg ?_ (hw z)
    by_cases hz : z = 0
    · simp [coupling, hz]
    exact ((ferromagnetic hs').1 z hz).le
  · by_cases hz : z = 0
    · rw [coupling, if_pos hz, zero_mul]
      exact tsum_nonneg fun n => hp (n,z)
    change coupling s z * w z ≤ ∑' n : ℕ, f (n,z)
    rw [(hcol z).tsum_eq]
    simp [coupling, hz]

end ConformalQFT.Lattice
