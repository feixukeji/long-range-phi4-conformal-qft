import ConformalPhi4.WardNeutralBound

/-! The even projection of the source acting on the transported unit
costs two powers of the current mass. This also applies to a joined
mark first introduced at a later source time. -/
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
open Volume
variable {j : E3 → ℝ} {b : ℝ}

def unitCap (P : Plan N) := 1028 * blockCost P

lemma unitCap_big (P : Plan N) : 1 ≤ unitCap P := by unfold unitCap; linarith [block_big P]

private lemma even_diag {X : Type} [AddCommGroup X] [Module ℝ X]
    (T E : Module.End ℝ X) (u : X) (hu : E u = u) :
    E (T (E u)) + (T (u-E u) - E (T (u-E u))) = E (T u) := by simp [hu]

private lemma even_swap {X : Type} [AddCommGroup X] [Module ℝ X]
    (T E : Module.End ℝ X) (u v : X) : E (T (u+v)) = E (T v) + E (T u) := by
  rw [map_add,map_add,add_comm]

include I cuts h room in
theorem change_size (n i : ℕ) (Q : Change F (n+i) j b) (hb : 0 ≤ b) (a : ℝ) (w : A.RealV) :
    let V := Q.map (a • F.neutral n i + w)
    Anchored.size V.val ≤ b * mass j * (|a| * unitCap P + Anchored.size w.val) ∧
    Anchored.size (A.realEven V).val ≤ b * mass j * Anchored.size w.val +
      b * (mass j)^2 * (|a| * unitCap P) := by
  intro V
  have ht : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  let u := a • F.neutral n i
  have he : A.realEven u = u := by unfold u; rw [map_smul,neutral_even]
  have hu : Anchored.size u.val ≤ |a| * unitCap P := by
    unfold u
    rw [Submodule.coe_smul_of_tower,map_smul_eq_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (F.neutral_size I cuts h room n i) (abs_nonneg _)
  constructor
  · refine (Q.field _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (map_add_le_add Anchored.size u.val w.val).trans (add_le_add hu le_rfl)
  · have hd : diagonalR A Q.map u = A.realEven (Q.map u) := by
      exact even_diag (X := A.RealV) Q.map A.realEven u he
    have h₁ := Q.field_diag u
    rw [hd] at h₁
    have h₂ := (even_contract (Q.map w)).trans (Q.field w)
    have h₃ : A.realEven V = A.realEven (Q.map w) + A.realEven (Q.map u) := by
      exact even_swap (X := A.RealV) Q.map A.realEven u w
    rw [h₃,Submodule.coe_add]
    exact (map_add_le_add _ _ _).trans (add_le_add h₂
      (h₁.trans (mul_le_mul_of_nonneg_left hu (by positivity))))

lemma numeric_change {b F K t s a x : ℝ} (hb : 0 ≤ b) (hF : 0 ≤ F)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hc : t ≤ F*s) (hx : 0 ≤ x)
    (hu : b*F*unitCap P ≤ K) (hv : b*F^2*unitCap P ≤ K) :
    b*t*(|a| * unitCap P+x) ≤ K*s*(|a|+x) ∧
    b*t*x + b*t^2*(|a| * unitCap P) ≤ K*(s*x+s^2* |a|) := by
  have hl := unitCap_big P
  have h₀ := zero_le_one.trans hl
  have h₁ := (le_mul_of_one_le_right (mul_nonneg hb hF) hl).trans hu
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb) hx
  constructor
  · have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb)
      (mul_nonneg (abs_nonneg a) h₀)
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hu (mul_nonneg hs (abs_nonneg a)),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hs hx)]
  · have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hc 2) hb)
      (mul_nonneg (abs_nonneg a) h₀)
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hv (mul_nonneg (sq_nonneg s) (abs_nonneg a)),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hs hx)]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
