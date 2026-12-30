import ConformalPhi4.WardMobileBox

/-! A bound on the shifted source unit independent of the center
of the enclosing box. -/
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

open Dynamics
open FSp BMS.Reality

namespace TestAt
variable {x₀ : R3}

theorem outside (A : D.Dynamics P ε) (n : ℕ) (hf : TestAt x₀ R M f)
    (hr : R+2 ≤ (r:ℝ)) {x : Blk} (hx : x.lev = 0) (hn : x ∉ boxAt x₀ r) (a : Fin 3 → ℕ) :
    qI x (pa a) (offset A n f) = 0 := by
  let S := {z : E3 | R+1 < dist (euclid z) x₀}
  have hS : IsOpen S := isOpen_lt continuous_const (euclid.continuous.dist continuous_const)
  have hz : ∀ z ∈ S, (offset A n f : E3 → ℝ) z = 0 := by
    intro z h
    by_contra hv
    obtain ⟨y,hy,ht⟩ := H_support D (dim_lower A) P.L1.le n f hv
    have he := (dist_triangle (euclid z) y x₀).trans
      (add_le_add ht (Metric.mem_closedBall.mp (hf.1 hy)))
    rw [add_comm (1:ℝ)] at he
    exact not_lt.mpr he h
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (cb_meas x)] with y hy
  change (pa a (offset A n f) : E3 → ℝ) y ^ 2 = 0
  rw [pa_loc hS a hz y ?_,zero_pow (by decide : 2 ≠ 0)]
  change R+1 < dist (euclid y) x₀
  by_contra! h
  exact hn (member hr hx (cb_sub_cube hy) h)

theorem regulator (A : D.Dynamics P ε) (n : ℕ) (hf : TestAt x₀ R M f)
    (hr : R+2 ≤ (r:ℝ)) (hx : Level X) :
    largeReg (2*P.κ) (restrictSmooth A.S.rg.σ A.S.rg.hσ X (offset A n f)) ≤
      shiftCost D P.κ M r := by
  rw [largeReg_restrictSmooth,← Real.exp_sum,shiftCost,Real.exp_le_exp]
  let t := (mi 6).filter fun a => a ≠ 0
  let b := fun x => 2*P.κ * ∑ a ∈ t, qI x (pa a) (offset A n f)
  have hp := P.κp
  have hb (x) (_ : x ∈ boxAt x₀ r) : b x ≤ 2*P.κ * ((mi 6).card * (D.massD [] * M)^2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum (fun a ha => offset_qI A n hf.bounded x a (mem_filter.mp ha).1)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (sq_nonneg _)
  change ∑ x ∈ X, b x ≤ _
  rw [← sum_filter_of_ne (p := fun x => x ∈ boxAt x₀ r) (fun x h hx' =>
    by_contra fun hn => hx' (by simp [b,outside A n hf hr (hx x h) hn]))]
  refine (sum_le_sum_of_subset_of_nonneg (show X.filter (· ∈ boxAt x₀ r) ⊆ boxAt x₀ r from
    fun _ h => (mem_filter.mp h).2) (fun x _ _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => qI_nonneg _ _ _))).trans ?_
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (boxAt_card _ _)) (by positivity)

end TestAt

variable (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hu : UnitsSmall P ε)
  (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))

def mobileSeed (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (x : R3) (f : Test) :=
  translate A (offset A n f) (unitMark A g m n (boxAt x r))

include hc he hu hs hf hr in
theorem mobile_seed (n : ℕ) :
    let w := mobileSeed A g m n r x f
    let a := ENNReal.ofReal (startPrice D P M r)
    RealData w ∧ large A 0 0 (2*P.κ) w ≤ a ∧ Volume.star A 0 0 w ≤ a ∧
      ∃ k : Family A, values k = w ∧ Volume.Input A (2*P.κ) (boxAt x r) k := by
  intro w a
  have hb := boxAt_poly P.odd.pos x r
  obtain ⟨ha,hre,hb',_⟩ := unit_bound hc he hu n hb
  have hm : large A 0 0 (2*P.κ) w ≤ a := by
    unfold a startPrice
    rw [ENNReal.ofReal_mul (show 0 ≤ shiftCost D P.κ M r from (Real.exp_pos _).le)]
    exact (move_large 0 ha (fun _ hx => TestAt.regulator A n hf hr hx)).trans
      (mul_le_mul_of_nonneg_left (hb'.trans (ENNReal.ofReal_le_ofReal
        (Fill.price_mono (one_le_pow₀ P.L1.le) zero_le_one (boxAt_card x r)))) zero_le)
  exact ⟨fun X φ => hre X _,hm,(star_le_large A hs w _).trans hm,
    realize hs hb (shift_support ha _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm)⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial

