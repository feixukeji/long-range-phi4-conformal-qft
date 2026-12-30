import ConformalPhi4.WardPointReach
import ConformalPhi4.WardMovingScalar

/-! Uniform shrinking of a translated source region. An interval can
straddle a boundary indefinitely. Two consecutive indices in each
coordinate always suffice after the finite prefix. -/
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
variable (hX : IsPoly P.L 0 X) (hx : y ∈ X) (hB : X.card ≤ r)

def spanLE (X : Finset Blk) (n : ℕ) :=
  ∀ u ∈ X, ∀ v ∈ X, ∀ a, |u.pos a - v.pos a| ≤ (n:ℤ)

include hX hx hB in
lemma along_region (i : ℕ) :
    IsPoly P.L 0 (regionAt P.L X i) ∧ anchorAt P.L y i ∈ regionAt P.L X i ∧
      (regionAt P.L X i).card ≤ r := by
  induction i with
  | zero => exact ⟨hX,hx,hB⟩
  | succ i ih =>
    rw [regionAt_succ,anchor_step]
    exact ⟨next_poly ih.1,next_mem _ ih.2.1,(next_card _ _).trans ih.2.2⟩

lemma span_next (ho : Odd L) (hL : 3 ≤ L) (h : spanLE X n) :
    spanLE (nextRegion L X) (max 1 (n-1)) := by
  intro a ha b hb i
  obtain ⟨_,ha',rfl⟩ := mem_image.mp ha
  obtain ⟨_,hb',rfl⟩ := mem_image.mp hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb'
  change |par L u.pos i - par L v.pos i| ≤ _
  have h₁ : 2*|u.pos i - (L:ℤ)*par L u.pos i| ≤ L-1 := par_bound ho _
  have h₂ : 2*|v.pos i - (L:ℤ)*par L v.pos i| ≤ L-1 := par_bound ho _
  have h₃ := h u hu v hv i
  have hl : 3 ≤ (L:ℤ) := by exact_mod_cast hL
  have h₄ : (L:ℤ)*|par L u.pos i - par L v.pos i| ≤ (n:ℤ) + (L-1) := by
    conv_lhs => lhs; rw [← abs_of_pos (by omega : (0:ℤ) < L)]
    rw [← abs_mul,mul_sub,abs_le]
    rw [abs_le] at h₃
    rw [← abs_of_pos (by decide : (0:ℤ)<2),← abs_mul,abs_le] at h₁ h₂
    omega
  by_contra hn
  have ht : (2:ℤ) ≤ |par L u.pos i - par L v.pos i| := by omega
  have hu' : (n:ℤ) ≤ |par L u.pos i - par L v.pos i| := by omega
  nlinarith

include hX hB in
lemma span_region (i : ℕ) :
    spanLE (regionAt P.L X i) (max 1 (2*r-i)) := by
  induction i with
  | zero =>
    intro u hu v hv a
    have h : |u.pos a - v.pos a| ≤ 2*(X.card:ℤ) := by
      exact_mod_cast polymer_diameter P.odd.pos hX hu hv a
    omega
  | succ i ih =>
    rw [show max 1 (2*r-(i+1)) = max 1 (max 1 (2*r-i)-1) by omega,regionAt_succ]
    exact span_next P.odd (by have := P.L180; omega) ih

lemma eight_of_span (hx : ∀ x ∈ X, x.lev = 0) (h : spanLE X 1) : X.card ≤ 8 := by
  let p : X → Fin 3 → Fin 2 := fun u i =>
    ⟨(u.val.pos i % 2).toNat, by omega⟩
  have hp : Function.Injective p := by
    intro u v he
    apply Subtype.ext
    apply Blk.ext ((hx _ u.property).trans (hx _ v.property).symm)
    funext i
    have ha : (u.val.pos i % 2).toNat = (v.val.pos i % 2).toNat :=
      congrArg Fin.val (congrFun he i)
    have hb := abs_le.mp (h _ u.property _ v.property i)
    omega
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective p hp

include hX hx hB in
theorem eight_region (hi : 2*r ≤ i) : (regionAt P.L X i).card ≤ 8 := by
  have h := span_region hX hB i
  rw [Nat.sub_eq_zero_of_le hi,max_eq_left (by decide : 0 ≤ 1)] at h
  exact eight_of_span (along_region hX hx hB i).1.2 h

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
