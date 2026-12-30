import ConformalPhi4.UV.Prefix.Slice

/-! 同一周期算子在有限前缀上的估计。不假设此后仍处于临界盒。 -/
namespace ConformalPhi4.Volume
noncomputable section
open Flow.FC.UV (Through)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/- Volume/Background 的有限前缀形式。 -/
section
open MeasureTheory Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε}

theorem background_update_through {n : ℕ} (h : Through A g m n) (j : E3 → ℝ) (k k' : Data A) :
    A.bulkInput g m (n+1) =
      relabelRemainder P.L 0 1 (corner A g m n j k k' 0 0) := by
  rw [corner_zero]
  unfold Dynamics.bulkInput Dynamics.input
  rw [h.step,relabel_input P.odd.pos,← A.next]
  apply congrArg (relabelRemainder P.L 0 1)
  funext X φ
  exact step_add_back P.L P.odd (scalingDimension ε) A.J.D.cov A.J.M.P A.J.v
    (A.input g m n) X φ

end

/- Volume/Corners 的有限前缀形式。 -/
section
open Finset MeasureTheory
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical
variable {a : ℕ} [NeZero a] {X : Finset (Site a)} {f : Site a → Grid} {φ : Sm}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}

omit [NeZero P.L] in
theorem block_corner_through (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n) (hp : φ ∈ periodicSet a)
    (j : E3 → ℝ) (k k' : Data A) (u v : ℂ) {Z : Finset Blk} (hz : IsPoly P.L 1 Z) :
    let s := actual a A g m n φ
    BMS.finiteStep P.L A.J.M.P (nb Z) s.blockV (fineCorner A g m n φ j k k' u v)
      (fineP A g m n φ) s.blockF s.blockE Z = evalData A (corner A g m n j k k' u v) Z φ := by
  intro s
  unfold evalData corner
  simp only [if_pos hz]
  refine finiteStep_congr P.odd hz.2 ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [dif_pos hx,shrinkField_restrictSmooth]
    exact actual_blockV A g m n hp x
  · intro Y hy
    funext ζ
    rw [dif_pos hy,shrinkField_restrictSmooth]
    simp only [fineCorner,evalData,map_add,down,add_comm (restrictSmooth _ _ _ ζ)]
  · intro x hx
    funext ζ
    rw [dif_pos hx,shrinkField_restrictSmooth]
    unfold fineP ordinaryP
    rw [quartic_eq,massTerm_eq,ctAt,wick_next]
    have he : (A.J.D.C:E3 → ℝ) 0 = D.P (scalingDimension ε) 0 1 0 := wick_eq _
    rw [he]; rfl
  · intro l hl W hw
    rw [dif_pos hl,restrictField_restrictSmooth]
    exact actual_extract_through ha h hp (hz.2 l hl) hw
  · intro l hl
    exact actual_vacuum_through ha h φ (hz.2 l hl)
local instance (priority := high) cornerEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem Lift.actual_corner_through (hx : Lift X f) (hc : Cluster.Conn Adj X)
    (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n) (hp : φ ∈ periodicSet a)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (j : E3 → ℝ) (k k' : Data A) (u v : ℂ) {K : Activities (a*P.L)}
    (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y)
      (fineCorner A g m n φ j k k' u v (Y.image (lower P.L f)))) :
    (actual a A g m n φ).output γ K X =
      evalData A (corner A g m n j k k' u v) (X.image (upper f)) φ := by
  refine (hx.blockFormula A ha law (fineCorner A g m n φ j k k' u v) (fineP A g m n φ) hk ?_).trans
    (block_corner_through ha h hp j k k' u v (hx.polymer hc P.odd.pos 1))
  intro i hi
  exact copy_p (by omega) P.odd hx (down_periodic P.odd.pos hp ε)
    A.S.rg.hσ (quartic A g m n) (massTerm A g m n) _ _ i hi

end

/- Volume/Recursion 的有限前缀形式。 -/
section
open Finset MeasureTheory
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Cluster Classical
local instance (priority := high) recEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a : ℕ} [NeZero a] {X : Finset (Site a)} {f : Site a → Grid} {φ : Sm}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
omit [NeZero P.L] in

theorem regular_bulk_through {n : ℕ} (h : Through A g m n) (Y) : Regular (A.bulkInput g m n Y) := by
  obtain ⟨k,hk⟩ := h.represents
  exact ⟨k Y,congrFun hk Y⟩

theorem Lift.bulk_step_through (hx : Lift X f) (hc : Conn Adj X)
    (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n) (hp : φ ∈ periodicSet a)
    (hm : Matches A (torusK A g m n (a*P.L)) (A.bulkInput g m n) X f) :
    torusK A g m (n+1) a X φ =
      evalData A (A.bulkInput g m (n+1)) (X.image (block 0 ∘ f)) φ := by
  rw [background_update_through h 0 0 0,hx.relabel hc,torusK]
  refine hx.actual_corner_through hc ha h hp (lawAt_spec A a) _ _ _ _ _ ?_
  intro Y hy
  unfold fineCorner
  simpa only [zero_mul,add_zero] using hm.copy (regular_bulk_through h) hp Y hy

theorem torusK_eq_through {n : ℕ} (h : Through A g m n) (ha : 29 ≤ a) (hx : Lift X f)
    (hp : φ ∈ periodicSet a) :
    torusK A g m n a X φ = evalData A (A.bulkInput g m n) (X.image (block 0 ∘ f)) φ := by
  induction n generalizing a X f φ with
  | zero => rw [torusK_zero,bare_input]; rfl
  | succ n ih =>
    have prev := h.prev
    by_cases hc : Conn Adj X
    · refine hx.bulk_step_through hc ha prev hp ?_
      intro Y hy ψ hψ
      have hs : Y ⊆ children P.L X := fun y hY =>
        mem_child_chart.mpr (hy (mem_image_of_mem _ hY))
      exact ih prev (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))
        ((hx.children (by omega) P.odd (by exact_mod_cast P.L1)).mono hs) hψ
    · have hn : ¬ IsPoly P.L 0 (X.image (block 0 ∘ f)) := by
        intro hu
        have he : project a (X.image (block 0 ∘ f)) = X := hx.project_blocks 0
        exact hc (he ▸ projected_conn P.odd.pos hu)
      rw [torusK_supported A g m (n+1) X hc,background_update_through prev 0 0 0,evalData,
        relabelRemainder_supported _ _ hn]
      rfl

end

/- Volume/Pinned 的有限前缀形式。 -/
section
open Finset
open scoped ENNReal
open Tiling Cluster BMS Flow Flow.FC Classical
variable {a L : ℕ} {X : Finset (Site a)}
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε}

theorem short_bulk_through [NeZero a] (e : P.A * ε ≤ 1) {k : ℕ} (hc : Through A g m k) (b : Grid) :
    let t := D.center P.L ε
    let w := fun X : Finset (Site a) => ENNReal.ofReal ((P.L:ℝ)^(5*X.card))
    let K := fun X : Finset (Site a) => A.bulkInput g m k (lifted 0 b X)
    (∑ X ∈ shortAt a b, w X * fieldNorm A.S.rg.h P.κ (K X)) ≤
      ENNReal.ofReal (P.CL * t^(1/2:ℝ)) + ENNReal.ofReal (P.A * t^(3/4-ηB)) ∧
    (∑ X ∈ shortAt a b, w X * zeroFieldNorm A.S.rg.t (K X)) ≤
      ENNReal.ofReal (P.CL * t^2) + ENNReal.ofReal (P.A * t^(11/4-ηB)) := by
  intro t w K
  have h := hc.input_bounds e
  have ha := lifted_pinned (a := a) P.odd.pos 0 0 b
  simp only [zero_mul,Real.rpow_zero,one_mul] at ha
  exact ⟨(ha _).trans h.1,(ha _).trans h.2⟩

end

/- Volume/ShortJets 的有限前缀形式。 -/
section
open MeasureTheory Finset
open scoped ENNReal
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Classical
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {n : ℕ}
  {X : Finset (Site a)} {f : Site a → Grid} {h κ : ℝ}

theorem short_jets_through (ha : 29 ≤ a) (e : P.A * ε ≤ 1) {k : ℕ} (hc : Through A g m k) (b : Grid) :
    let t := D.center P.L ε
    let w := fun X : Finset (Site a) => ENNReal.ofReal ((P.L:ℝ)^(5*X.card))
    let K := torusK A g m k a
    (∑ X ∈ shortAt a b, w X * hCost A.S.rg.h P.κ X (K X)) ≤
      ENNReal.ofReal (P.CL * t^(1/2:ℝ)) + ENNReal.ofReal (P.A * t^(3/4-ηB)) ∧
    (∑ X ∈ shortAt a b, w X * zeroCost A.S.rg.t X (K X)) ≤
      ENNReal.ofReal (P.CL * t^2) + ENNReal.ofReal (P.A * t^(11/4-ηB)) := by
  intro t w K
  have hu := short_bulk_through (a := a) e hc b
  have hx (X) (hX : X ∈ shortAt a b) : Lift X (rooted b X) :=
    (rooted_spec (mem_filter.mp hX).2.2.1 (mem_filter.mp hX).2.2.2).1
  exact ⟨(sum_le_sum (fun X hX => mul_le_mul_of_nonneg_left
    ((hx X hX).jet_cost (h_pos A) P.κ (u := K X) (regular_bulk_through hc)
      (fun _ hp => torusK_eq_through hc ha (hx X hX) hp)).1 zero_le)).trans hu.1,
    (sum_le_sum (fun X hX => mul_le_mul_of_nonneg_left
    ((hx X hX).jet_cost (t_pos A) P.κ (u := K X) (regular_bulk_through hc)
      (fun _ hp => torusK_eq_through hc ha (hx X hX) hp)).2 zero_le)).trans hu.2⟩

end

/- Volume/SmallJets 的有限前缀形式。 -/
section
open Finset MeasureTheory
open scoped ENNReal
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Cluster Classical
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {h κ : ℝ}
  {X : Finset (Site a)} {u : Sm → ℂ}
omit [NeZero P.L] in

lemma remainder_short_through {n : ℕ} (hc : Through A g m n) (b : Grid) :
    (∑ Y ∈ shortAt a b, ENNReal.ofReal ((P.L:ℝ)^(5*Y.card)) *
      fieldNorm A.S.rg.h P.κ ((A.input g m n).R (lifted 0 b Y))) ≤
      ENNReal.ofReal (P.A * (D.center P.L ε)^(3/4-ηB)) := by
  have h := lifted_pinned (a := a) P.odd.pos 0 0 b
    (fun Y => fieldNorm A.S.rg.h P.κ ((A.input g m n).R Y))
  simp only [zero_mul,Real.rpow_zero,one_mul] at h
  exact h.trans (hc.adm).activity
local instance (priority := high) smallJetEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem small_jets_through (ha : 29 ≤ a) (e : P.A*ε ≤ 1) {n : ℕ} (hc : Through A g m n) :
    RootBound (latticeBase (D.center P.L ε))
      (shortPart (jetCost A.S.rg.h P.κ (torusK A g m n a))) (shortBudget P (D.center P.L ε)) := by
  let d := D.center P.L ε
  let b := latticeBase d
  let K := torusK A g m n a
  let k := jetCost A.S.rg.h P.κ K
  have hd : 0 < d := A.S.pos
  have hb : 1 ≤ b := latticeBase_one hd (A.S.range.2.trans e)
  have hb' := zero_le_one.trans hb
  have hn (X) : 0 ≤ k X := ENNReal.toReal_nonneg
  refine ⟨fun X => by unfold shortPart; split <;> [exact hn _;exact le_rfl],fun i => ?_⟩
  rw [short_restrict_sum (by omega) (jetCost_supported (torusK_supported A g m n) _ _)]
  let S := shortAt a (rep i)
  let w := fun X : Finset (Site a) => ENNReal.ofReal ((P.L:ℝ)^(5*X.card))
  let r := fun X : Finset (Site a) => fieldNorm A.S.rg.h P.κ ((A.input g m n).R (lifted 0 (rep i) X))
  have hw (X) : 1 ≤ w X := ENNReal.one_le_ofReal.mpr (one_le_pow₀ P.L1.le)
  have h₁ : (∑ Y ∈ S, k Y) ≤ P.CL*d^(1/2:ℝ) + P.A*d^(3/4-ηB) := by
    have hp := P.Cp
    have hq := P.Ap
    refine enn_root_to_real S w (fun Y => hCost A.S.rg.h P.κ Y (K Y)) hw (by positivity) ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (short_jets_through ha e hc (rep i)).1
  have h₂ := enn_root_to_real S w r hw (b := P.A*d^(3/4-ηB)) (by have := P.Ap; have := A.S.pos; positivity)
    (remainder_short_through hc (rep i))
  have ht (Y) (hy : Y ∈ S) (hl : 3 ≤ Y.card) : k Y ≤ (r Y).toReal := by
    obtain ⟨_,hi,hy'⟩ := short_spec hy
    have hx := (rooted_spec hi hy').1
    have hp := (hx.jet_cost (h_pos A) P.κ (u := K Y) (regular_bulk_through hc)
      (fun _ hv => torusK_eq_through hc ha hx hv)).1
    have hcard : 3 ≤ (Y.image (block 0 ∘ rooted (rep i) Y)).card :=
      hl.trans_eq (lifted_card hi hy' 0).symm
    rw [three_bulk A g m n hcard] at hp
    have hf : r Y ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_
        (remainder_short_through (a := a) hc (rep i)))
      exact (le_mul_of_one_le_left zero_le (hw Y)).trans (single_le_sum (f := fun Z => w Z * r Z) (fun _ _ => zero_le) hy)
    exact ENNReal.toReal_mono hf hp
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
end
end ConformalPhi4.Volume
