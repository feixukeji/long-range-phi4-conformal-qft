import ConformalPhi4.BMSProbe
import ConformalPhi4.BMSComplexBox

/-! 先做有限维 Cauchy 估计，再取方向、基场、根块的上确界。 -/

open scoped ENNReal
open Finset
namespace ConformalPhi4.BMS

open Tiling Classical
variable {σ : ℕ} {hσ : 2 ≤ σ} {L i : ℕ} {d : ℝ}

/-- 在同一直线圆盘内，各合法聚合物的各阶方向导数解析。 -/
structure JetLine (L i : ℕ) (d : ℝ) (R : ℂ → RemainderData σ hσ) : Prop where
  left : ∀ X, IsPoly L i X → ContDiff ℝ 9 (R 0 X)
  right : ∀ X, IsPoly L i X → ContDiff ℝ 9 (R 1 X)
  diff : ∀ X, IsPoly L i X → ∀ (φ : Field σ hσ X) (j : ℕ), j ≤ 9 →
    ∀ f : Fin j → Field σ hσ X, DifferentiableOn ℂ
      (fun z => iteratedFDeriv ℝ j (R z X) φ f) (lineDisk d)

namespace JetLine

variable {R : ℂ → RemainderData σ hσ} (H : JetLine L i d R)
include H

theorem jet {X : Finset Blk} (hX : IsPoly L i X) (φ : Field σ hσ X) (h : ℝ) :
    fieldJet h ((R 1 - R 0) X) φ ≤ probe d (fun z => fieldJet h (R z X) φ) := by
  let c (j : ℕ) := ENNReal.ofReal (h ^ j / j.factorial)
  let A (j : ℕ) (z : ℂ) := sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ j (R z X) φ)
  refine le_trans ?_ (probe_sum (d := d) (range 10) (fun j z => c j * A j z))
  unfold fieldJet activityJet
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hj)
  refine le_trans ?_ (probe_mul (A := A j) (c j) ENNReal.ofReal_ne_top)
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [Pi.sub_apply, iteratedFDeriv_sub_apply
    ((H.right X hX).of_le (by exact_mod_cast hj')).contDiffAt
    ((H.left X hX).of_le (by exact_mod_cast hj')).contDiffAt]
  apply iSup_le
  intro f
  let g (k : Fin j) := (f k).val
  refine (probe_single (H.diff X hX φ j hj' g)).trans (probe_mono fun z => ?_)
  exact le_iSup (fun u => ENNReal.ofReal ‖iteratedFDeriv ℝ j (R z X) φ fun k => (u k).val‖) f

theorem field {X : Finset Blk} (hX : IsPoly L i X) (h κ : ℝ) :
    fieldNorm h κ ((R 1 - R 0) X) ≤ probe d (fun z => fieldNorm h κ (R z X)) := by
  refine iSup_le fun φ => ?_
  let c := (ENNReal.ofReal (largeReg κ φ))⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [div_eq_mul_inv, mul_comm]
  refine (mul_le_mul_of_nonneg_left (H.jet hX φ h) zero_le).trans
    ((probe_mul c hc).trans (probe_mono fun z => ?_))
  unfold c
  rw [mul_comm, ← div_eq_mul_inv]
  exact le_iSup (fun ψ => fieldJet h (R z X) ψ / ENNReal.ofReal (largeReg κ ψ)) φ

omit H in
private theorem polymer (N : ∀ X : Finset Blk, (Field σ hσ X → ℂ) → ℝ≥0∞)
    (p : ℝ) (hN : ∀ X, IsPoly L i X → N X ((R 1 - R 0) X) ≤ probe d (fun z => N X (R z X))) :
    polymerNorm L i p (fun X => N X ((R 1 - R 0) X)) ≤
      probe d (fun z => polymerNorm L i p (fun X => N X (R z X))) := by
  refine iSup_le fun x => ?_
  let T := {X : Finset Blk // IsPoly L i X ∧ x.val ∈ X}
  let f (X : T) (z : ℂ) := polymerWeight L p X.val * N X.val (R z X.val)
  refine le_trans ?_ ((probe_tsum (d := d) f).trans (probe_mono (fun z => ?_)))
  · refine ENNReal.tsum_le_tsum fun X => ?_
    exact (mul_le_mul_of_nonneg_left (hN _ X.property.1) zero_le).trans
      (probe_mul _ ENNReal.ofReal_ne_top)
  · exact le_iSup (fun y : {x : Blk // x.lev = i} =>
      ∑' X : {X // IsPoly L i X ∧ y.val ∈ X},
        polymerWeight L p X.val * N X.val (R z X.val)) x

theorem weighted (p h κ t : ℝ) {E : ℝ≥0∞} (hE : E ≠ ⊤) :
    E * globalFieldNorm L i p h κ (R 1 - R 0) ≤
      probe d (fun z => E * globalFieldNorm L i p h κ (R z)) ∧
    globalZeroNorm L i p t (R 1 - R 0) ≤ probe d (fun z => globalZeroNorm L i p t (R z)) := by
  have hf := polymer (R := R) (L := L) (i := i) (d := d) (fun _ => fieldNorm h κ) p
    (fun _ hX => H.field hX h κ)
  exact ⟨(mul_le_mul_of_nonneg_left hf zero_le).trans (probe_mul _ hE),
    polymer (fun _ => zeroFieldNorm t) p (fun _ hX => H.jet hX 0 t)⟩

end JetLine
end ConformalPhi4.BMS
