import ConformalPhi4.Point.CenteredTail

/-! §7 amplitude 的统一输出。任意位置的振幅、各小覆盖的校正系数，
以及一对进入中心块后的差分，使用同一组代表。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit.PointCase
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp Tiling
open Dynamics.Frame
set_option maxHeartbeats 2600000
set_option maxRecDepth 5400
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B K : ℝ} {A : D.Dynamics P ε} {ν : Law}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P}
  {i k : ℕ} {x y : Blk} {z t : E3}

lemma close_anchor (P : Plan N) (hy : y.lev = 0) (hz : z ∈ cube y.pos)
    (h : 2*‖euclid z‖ < (P.L:ℝ)^k) : Initial.anchorAt P.L y k = Δ₀ := by
  let a := Initial.anchorAt P.L y k
  have hc := Initial.anchor_cube P.odd hz k
  have hp := pow_pos (zero_lt_one.trans P.L1) k
  refine Blk.ext (anchor_level _ hy k) (funext fun j => ?_)
  have h₀ : |((P.L:ℝ)^k)⁻¹ * z j| < 1/2 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,div_lt_iff₀ hp]
    have hh : |z j| ≤ ‖euclid z‖ := PiLp.norm_apply_le (euclid z) j
    linarith
  have h₁ : |((P.L:ℝ)^k)⁻¹ * z j - (a.pos j:ℝ)| ≤ 1/2 := mem_cube.mp hc j
  have h₂ : |(a.pos j:ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [abs_lt.mp h₀,abs_le.mp h₁]
  have h₃ : |a.pos j| < 1 := by exact_mod_cast h₂
  change a.pos j = 0
  rw [abs_lt] at h₃
  omega

def amplitudeSize {x y : Blk} {z t : E3} (u : MovingPath F x z) (w : MovingPath F y t)
    (hx : Initial.anchorAt P.L x k = Δ₀) (hy : Initial.anchorAt P.L y k = Δ₀) (i : ℕ) :=
  Anchored.size (atCenter u (stays_center hx i) - atCenter w (stays_center hy i)).val

def fastPrice (_A : D.Dynamics P ε) (K : ℝ) :=
  (1+readPrice P .linear) * (2*K) / ε^2

variable (d : PointCase F U ν)

include d in
lemma joined_bound (u : MovingPath F x z) (w : MovingPath F y t)
    (hx : Initial.anchorAt P.L x k = Δ₀) (hy : Initial.anchorAt P.L y k = Δ₀)
    (hu : Anchored.size (u.v k).value ≤ K) (hw : Anchored.size (w.v k).value ≤ K) (i : ℕ) :
    amplitudeSize u w hx hy i ≤ fastPrice A K * pointRem P ε ^ i := by
  let v := fun j => atCenter u (stays_center hx j) - atCenter w (stays_center hy j)
  have h₀ : A.combined (v 0).val ≤ 2*K := by
    have hsize : Anchored.size (v 0).val ≤ K+K := by
      rw [show (v 0).val = A.move hx (u.v k).value - A.move hy (w.v k).value from rfl]
      exact (map_sub_le_add _ _ _).trans (add_le_add
        ((move_size _ _).1.trans_le hu) ((move_size _ _).1.trans_le hw))
    rw [two_mul]
    refine le_trans ?_ hsize
    apply (ENNReal.ofReal_le_ofReal_iff (apply_nonneg _ _)).mp
    rw [combined_eq,Anchored.size_eq]
    exact PairPlan.mixed_le F.small _
  have h₁ : ε^2 * amplitudeSize u w hx hy i ≤ _ :=
    (le_max_right (Anchored.starNorm (v i).val) _).trans (d.arrived_decay u w hx hy i)
  have hp := (add_nonneg d.gap.1.hn d.gap.1.dn).trans d.gap.2
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₀ (pow_nonneg hp i))
    (add_nonneg zero_le_one (readPrice_pos _ _).le))
  have he := A.S.small.range.1
  rw [fastPrice,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).trans_le (h₂.trans_eq (by ring))

include d in
lemma same_cell (u : MovingPath F Δ₀ z) (w : MovingPath F Δ₀ t) (i : ℕ) :
    amplitudeSize u w (anchor_origin P 0) (anchor_origin P 0) i ≤
      diffPrice A * ‖euclid z-euclid t‖ * pointRem P ε ^ i := by
  let v := fun j => atCenter u (stays_center (anchor_origin P 0) j) -
    atCenter w (stays_center (anchor_origin P 0) j)
  have h₀ : A.combined (v 0).val ≤ initialPrice A * ‖euclid z-euclid t‖ := by
    refine F.bare_difference (i := 0) rfl (u := (v 0).val) (u.site 0).inside (w.site 0).inside ?_
    simp only [v,Submodule.coe_sub,center_value,u.initial,w.initial,MovingState.start_val,
      (u.site 0).value,(w.site 0).value]
    rfl
  have h₁ : ε^2 * amplitudeSize u w (anchor_origin P 0) (anchor_origin P 0) i ≤ _ :=
    (le_max_right (Anchored.starNorm (v i).val) _).trans
      (d.arrived_decay u w (anchor_origin P 0) (anchor_origin P 0) i)
  have hp := (add_nonneg d.gap.1.hn d.gap.1.dn).trans d.gap.2
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₀ (pow_nonneg hp i))
    (add_nonneg zero_le_one (readPrice_pos _ _).le))
  have he := A.S.small.range.1
  rw [diffPrice,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).trans_le (h₂.trans_eq (by ring))

include d in
theorem amplitude_estimates (h : TrialRoom D P ε) :
    ∃ K ≥ (0:ℝ), ∃ u : ∀ (y : Blk) (z : E3), y.lev = 0 → z ∈ cube y.pos → MovingPath F y z,
      (∀ y z hy hz i,
        Anchored.size ((u y z hy hz).v i).value ≤ K * ((P.L:ℝ)^(-scalingDimension ε))^i ∧
        ∑ X ∈ Flow.sm P.L (Initial.anchorAt P.L y i), |((u y z hy hz).v i).coeff X| ≤
          K * ((P.L:ℝ)^(-scalingDimension ε))^(i+1)) ∧
      (∀ x y z t hx hy hz ht k (ex : Initial.anchorAt P.L x k = Δ₀)
        (ey : Initial.anchorAt P.L y k = Δ₀) i,
        amplitudeSize (u x z hx hz) (u y t hy ht) ex ey i ≤
          fastPrice A K * ((P.L:ℝ)^(-scalingDimension ε))^k * pointRem P ε ^ i) ∧
      ∀ z t hz ht i, amplitudeSize (u Δ₀ z rfl hz) (u Δ₀ t rfl ht)
        (anchor_origin P 0) (anchor_origin P 0) i ≤
        diffPrice A * ‖euclid z-euclid t‖ * pointRem P ε ^ i := by
  obtain ⟨K,hK,hh⟩ := d.moving_amplitude h
  choose u hu using fun y z hy hz => hh (y := y) (z := z) hy hz
  refine ⟨K,hK,u,hu,?_,fun z t hz ht i => d.same_cell _ _ i⟩
  intro x y z t hx hy hz ht k ex ey i
  exact (d.joined_bound _ _ ex ey (hu x z hx hz k).1 (hu y t hy ht k).1 i).trans_eq
    (by unfold fastPrice; ring)

end
end ConformalPhi4.Limit.PointCase
