import ConformalQFT.BridgeEndInput

/-! Rooted lifts of short supports. On a set of three or more blocks
the quadratic part vanishes and only the remainder is charged. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Supported JetBd jetCost RootBound latticeBase shortPart shortBudget
  Room Grid shortAt lifted rooted rooted_spec hCost zeroCost rep)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
    {a : ℕ} [NeZero a] (ha : 29 ≤ a) (h : A.S.rg.size y ≤ 1) {K : Activities a}

namespace End

lemma pinned (b : Grid) (L : ℕ) (hL : 1 ≤ L) (f : Finset Blk → ℝ≥0∞) :
    (∑ X ∈ shortAt a b, ENNReal.ofReal ((L:ℝ)^(5*X.card)) * f (lifted 0 b X)) ≤
      polymerNorm L 0 0 f := by
  simpa only [zero_mul,Real.rpow_zero,one_mul] using Volume.lifted_pinned (a := a) hL 0 0 b f

lemma cost (he : Aligned A y J.D.cov.C K) {b : Grid} {X : Finset (Volume.Site a)}
    (hx : X ∈ shortAt a b) {r : ℝ} (hr : 0 < r) :
    hCost r P.κ X (K X) ≤ fieldNorm r P.κ (background A J y (lifted 0 b X)) ∧
    zeroCost r X (K X) ≤ zeroFieldNorm r (background A J y (lifted 0 b X)) := by
  obtain ⟨_,hi,hs⟩ := Volume.short_spec hx
  have hf := (rooted_spec hi hs).1
  exact hf.jet_cost (A := A) hr P.κ (u := K X) (v := background A J y) (regular A J y)
    (he X _ hf)

include h in
theorem short_jets (e : P.A * ε ≤ 1) (he : Aligned A y J.D.cov.C K) (b : Grid) :
    let d := D.center P.L ε
    let w := fun X : Finset (Volume.Site a) => ENNReal.ofReal ((P.L:ℝ)^(5*X.card))
    (∑ X ∈ shortAt a b, w X * hCost A.S.rg.h P.κ X (K X)) ≤
      ENNReal.ofReal (P.CL * d^(1/2:ℝ)) + ENNReal.ofReal (P.A * d^(3/4-ηB)) ∧
    (∑ X ∈ shortAt a b, w X * zeroCost A.S.rg.t X (K X)) ≤
      ENNReal.ofReal (P.CL * d^2) + ENNReal.ofReal (P.A * d^(11/4-ηB)) := by
  intro d w
  have hu := bounds A J y h e
  have hp := pinned (a := a) b P.L P.odd.pos
  exact ⟨(sum_le_sum (fun X hx => mul_le_mul_of_nonneg_left
    (cost A J y he hx (Volume.h_pos A)).1 zero_le)).trans
      ((hp (fun Y => fieldNorm A.S.rg.h P.κ (background A J y Y))).trans hu.1),
    (sum_le_sum (fun X hx => mul_le_mul_of_nonneg_left
    (cost A J y he hx (Volume.t_pos A)).2 zero_le)).trans
      ((hp (fun Y => zeroFieldNorm A.S.rg.t (background A J y Y))).trans hu.2)⟩

lemma three {X : Finset Blk} (hx : 3 ≤ X.card) :
    background A J y X = (A.S.rg.input y).R X := by
  funext φ
  simp [background,stepInputK,localQ,tX_empty hx]

include h in
lemma remainder (b : Grid) :
    (∑ X ∈ shortAt a b, ENNReal.ofReal ((P.L:ℝ)^(5*X.card)) *
      fieldNorm A.S.rg.h P.κ ((A.S.rg.input y).R (lifted 0 b X))) ≤
      ENNReal.ofReal (P.A * (D.center P.L ε)^(3/4-ηB)) :=
  (pinned b P.L P.odd.pos (fun Y => fieldNorm A.S.rg.h P.κ ((A.S.rg.input y).R Y))).trans
    (A.S.rg.input_adm A.budget.box h).activity

end End

local instance (priority := high) endEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

include ha h in
theorem small (room : Room A) (hk : Uniform A K) (he : Aligned A y J.D.cov.C K) :
    RootBound (latticeBase (D.center P.L ε)) (shortPart (jetCost A.S.rg.h P.κ K))
      (shortBudget P (D.center P.L ε)) := by
  let d := D.center P.L ε
  let b := latticeBase d
  let k := jetCost A.S.rg.h P.κ K
  have hd : 0 < d := A.S.pos
  have hb : 1 ≤ b := Volume.latticeBase_one hd (A.S.range.2.trans room.small)
  have hb' := zero_le_one.trans hb
  have hn (X) : 0 ≤ k X := ENNReal.toReal_nonneg
  refine ⟨fun X => by unfold shortPart; split <;> [exact hn _;exact le_rfl],fun i => ?_⟩
  rw [Volume.short_restrict_sum (by omega) (Volume.jetCost_supported hk.2.1 _ _)]
  let S := shortAt a (rep i)
  let w := fun X : Finset (Volume.Site a) => ENNReal.ofReal ((P.L:ℝ)^(5*X.card))
  let r := fun X : Finset (Volume.Site a) =>
    fieldNorm A.S.rg.h P.κ ((A.S.rg.input y).R (lifted 0 (rep i) X))
  have hw (X) : 1 ≤ w X := ENNReal.one_le_ofReal.mpr (one_le_pow₀ P.L1.le)
  have hp := P.Cp
  have hq := P.Ap
  have h₁ : (∑ Y ∈ S, k Y) ≤ P.CL*d^(1/2:ℝ) + P.A*d^(3/4-ηB) := by
    refine Volume.enn_root_to_real S w (fun Y => hCost A.S.rg.h P.κ Y (K Y)) hw (by positivity) ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (End.short_jets A J y h room.small he (rep i)).1
  have hr := End.remainder A y (a := a) h (rep i)
  have h₂ := Volume.enn_root_to_real S w r hw (b := P.A*d^(3/4-ηB)) (by positivity) hr
  have ht (Y) (hy : Y ∈ S) (hl : 3 ≤ Y.card) : k Y ≤ (r Y).toReal := by
    obtain ⟨_,hi,hy'⟩ := Volume.short_spec hy
    have hc := (End.cost A J y he hy (Volume.h_pos A)).1
    rw [End.three A J y (hl.trans_eq (Volume.lifted_card hi hy' 0).symm)] at hc
    have hf : r Y ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ hr)
      exact (le_mul_of_one_le_left zero_le (hw Y)).trans
        (single_le_sum (f := fun Z => w Z * r Z) (fun _ _ => zero_le) hy)
    exact ENNReal.toReal_mono hf hc
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hb' 2))
    (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hb' 8)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro Y hy
    obtain ⟨hy,hu⟩ := mem_filter.mp hy
    by_cases hv : Y.card ≤ 2
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hv) (hn Y))
        (mul_nonneg (pow_nonneg hb' _) ENNReal.toReal_nonneg)
    exact le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg hb' _) (hn _))
      (mul_le_mul (pow_le_pow_right₀ hb hu) (ht _ hy (by omega)) (hn _) (pow_nonneg hb' _))
  exact fun _ _ _ => add_nonneg (mul_nonneg (pow_nonneg hb' _) (hn _))
    (mul_nonneg (pow_nonneg hb' _) ENNReal.toReal_nonneg)

end
end ConformalQFT.Lattice.Bridge
