import ConformalPhi4.WardSourceActual
import ConformalPhi4.WardProjectionFamily

/-! Lemma 3.1 in the volume interface. The same threshold applies to
all source budgets, and both input regulators have the same output. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg

variable {a : ℝ} {v w : Data A}

lemma large_double (ha : a = P.κ ∨ a = 2*P.κ) :
    large A 0 0 (2*P.κ) v ≤ large A 0 0 a v := by
  rcases ha with rfl|rfl
  · exact Dynamics.field_mono (A := A) (by linarith [P.κp])
  · exact le_rfl

lemma Input.double (h : Input A a B k) (ha : a = P.κ ∨ a = 2*P.κ) : Input A (2*P.κ) B k :=
  ⟨h.1,h.2.1,ne_top_of_le_ne_top h.2.2.1 (large_double ha),h.2.2.2⟩

lemma Costs.weaken {c d : ℝ} (h : Costs A (2*P.κ) c v w) (ha : a = P.κ ∨ a = 2*P.κ) (hd : c ≤ d) :
    Costs A a d v w := by
  have h₁ := large_double (A := A) (v := v) ha
  have h₂ : mixed A 0 (2*P.κ) v ≤ mixed A 0 a v :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left h₁ zero_le)
  exact ⟨h.1.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hd) h₁ zero_le zero_le),
    h.2.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hd) h₂ zero_le zero_le)⟩

namespace SourcePlan

def scale (S : SourcePlan P) (t : ℝ) :=
  S.bothPrice * max (Real.sqrt (sourcePrice N.K₁ t)) (sourcePrice N.K₁ t)

lemma scale_pos (S : SourcePlan P) (t : ℝ) : 0 < S.scale t :=
  mul_pos S.both_pos ((mul_pos (Real.exp_pos _) N.kp).trans_le (le_max_right _ _))

theorem Ready.estimate {S : SourcePlan P} (R : S.Ready D ε) (t : ℝ) :
    SourceEstimate D P ε t (S.scale t) := by
  intro A g m H n a ha B k h j hj ht
  have hk := h.double ha
  obtain ⟨y,hy⟩ := hk.1.1.1
  obtain ⟨K,hK,⟨T⟩⟩ := R.line H hk hy n
  obtain ⟨h₁,h₂⟩ := source_noise A.J.M hj.1 ht
  have h₃ := R.difference H T hK hk hy h₁
  have ht₀ : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  refine ⟨R.at_mark H hk h₁ n,?_,?_⟩
  · rw [h₃]
    refine (R.costs H T hK hk hy h₁).weaken ha ?_
    rw [scale,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) ht₀) S.both_pos.le
  intro s hs hp
  rw [R.part_eq H T hK hk hy h₁ hs hp]
  refine (R.costs H T hK hk hy h₂).weaken ha ?_
  rw [scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) S.both_pos.le

end SourcePlan

/-- Exactly the source field of MarkInput. -/
theorem source_estimate (D : DCutoff) (hl : (4096:ℝ)^9 ≤ P.L) (hp : P.atWeight 10)
    {K₂ : ℝ} (h₂ : 0 < K₂) (hq : P.doubleAt (10+4) K₂) (hs : P.sourceAt) :
    ∃ C : ℝ → ℝ, ∀ᶠ ε in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t →
      0 < C t ∧ SourceEstimate D P ε t (C t) := by
  obtain ⟨S,hS⟩ := SourcePlan.choose D hl hp h₂ hq hs
  exact ⟨S.scale,hS.mono fun _ h t _ => ⟨S.scale_pos t,h.estimate t⟩⟩

theorem local_source {J K K₂ : ℝ} (L : LocalSteps D P K K₂ J) (h₂ : 0 < K₂) :
    ∃ C : ℝ → ℝ, ∀ᶠ ε in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t →
      0 < C t ∧ SourceEstimate D P ε t (C t) :=
  source_estimate D L.large L.ten h₂ L.doubled L.source

end
end ConformalPhi4.Volume
