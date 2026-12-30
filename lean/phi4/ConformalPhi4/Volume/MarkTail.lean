import ConformalPhi4.Volume.MarkStart

/-! Iterating the two directional bounds and discarding long marked
polymers, with arbitrary initial representatives. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m b : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {j : E3 → ℝ} {B : Finset Blk} {w : ∀ a, Activities a}

def marchBound (A : D.Dynamics P ε) (j : E3 → ℝ) (b : ℝ) : ℕ → ℝ
  | 0 => b
  | i+1 => markBound P (markScale A (sourceAt P.L (scalingDimension ε) j i)) (marchBound A j b i) 0

theorem march_bound (room : MarkRoom A) (he : P.A*ε ≤ P.cL)
    (h : A.Critical g m) (n : ℕ) (hb : IsPoly P.L 0 B) (hj : Located B j)
    (hw : ∀ a, [NeZero a] → 29 ≤ a → NormBound A (2*P.κ) (w a) b ∧ Carries (w a) B)
    (i : ℕ) (ha : 29 ≤ a) :
    NormBound A (if i = 0 then 2*P.κ else P.κ) (march A g m n j w i a) (marchBound A j b i) ∧
      Carries (march A g m n j w i a) (regionAt P.L B i) := by
  induction i generalizing a with
  | zero => simpa only [if_true,march,marchBound,regionAt,Function.iterate_zero,Function.id_def] using hw a ha
  | succ i ih =>
    obtain ⟨hu,hc⟩ := ih (a := a*P.L) (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))
    have hu' : NormBound A (2*P.κ) (march A g m n j w i (a*P.L)) (marchBound A j b i) := by
      split at hu
      · exact hu
      exact hu.double
    have hne : (regionAt P.L B i).Nonempty := by
      clear hu hc hu' ih
      induction i with
      | zero => exact hb.1.1
      | succ i ih => rw [regionAt_succ]; exact (ih.image _).image _
    obtain ⟨y,hy⟩ := hne
    have hh := hj.iterate P.odd (scalingDimension ε) i
    rw [march,marchBound,regionAt_succ,if_neg (Nat.succ_ne_zero _)]
    exact ⟨torusOne_bound room ha he h _ hh.1 (hc.source P.odd hh) hu' (hc _ hy),
      hc.one _ _ _ _ _⟩

omit [NeZero P.L] in
theorem NormBound.tail {κ : ℝ} {u : Activities a} (hu : NormBound A κ u b)
    (ht : A.S.rg.t ≤ A.S.rg.h) (s : Finset (Finset (Site a))) (hs : ∀ X ∈ s, a ≤ X.card) :
    (∑ X ∈ s, 2^X.card * jetCost A.S.rg.h κ u X) ≤ (a:ℝ)^3 / 2^a * b ∧
      (∑ X ∈ s, 2^X.card * (zeroCost A.S.rg.t X (u X)).toReal) ≤ (a:ℝ)^3 / 2^a * b := by
  have hL : (2:ℝ) * 2 ≤ (P.L:ℝ)^5 := (by norm_num : (2:ℝ)*2 ≤ 65536^5).trans
    (pow_le_pow_left₀ (by norm_num) P.large _)
  exact ⟨(hu.roots ht).1.long zero_le_two hL s hs,(hu.roots ht).2.long zero_le_two hL s hs⟩

omit [NeZero a] [NeZero P.L] in
theorem marked_tail_limit {κ : ℝ} (u : ∀ q : ℕ, Activities (q+3))
    (ht : A.S.rg.t ≤ A.S.rg.h)
    (hu : ∀ᶠ q in atTop, NormBound A κ (u q) b)
    (s : ∀ q : ℕ, Finset (Finset (Site (q+3)))) (hs : ∀ q, ∀ X ∈ s q, q+3 ≤ X.card) :
    Tendsto (fun q => ∑ X ∈ s q, 2^X.card * jetCost A.S.rg.h κ (u q) X)
      atTop (𝓝 0) ∧
    Tendsto (fun q => ∑ X ∈ s q, 2^X.card * (zeroCost A.S.rg.t X (u q X)).toReal)
      atTop (𝓝 0) := by
  have hv : Tendsto (fun q : ℕ => q+3) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun q => Nat.le_add_right q 3) tendsto_id
  have hi := ((tendsto_pow_const_div_const_pow_of_one_lt 3 (one_lt_two : (1:ℝ) < 2)).comp hv).mul_const b
  rw [zero_mul] at hi
  exact ⟨squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (hu.mono fun q hq => (hq.tail ht (s q) (hs q)).1) hi,
    squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (hu.mono fun q hq => (hq.tail ht (s q) (hs q)).2) hi⟩

omit [NeZero a] in
theorem march_winding (room : MarkRoom A) (he : P.A*ε ≤ P.cL)
    (h : A.Critical g m) (n : ℕ) (hb : IsPoly P.L 0 B) (hj : Located B j)
    (hw : ∀ a, [NeZero a] → 29 ≤ a → NormBound A (2*P.κ) (w a) b ∧ Carries (w a) B)
    (i : ℕ) :
    let u := fun q : ℕ => march A g m n j w i (q+3)
    let κ := if i = 0 then 2*P.κ else P.κ
    Tendsto (fun q => ∑ X ∈ windingSets (q+3), 2^X.card * jetCost A.S.rg.h κ (u q) X)
      atTop (𝓝 0) ∧
    Tendsto (fun q => ∑ X ∈ windingSets (q+3), 2^X.card * (zeroCost A.S.rg.t X (u q X)).toReal)
      atTop (𝓝 0) := by
  intro u κ
  refine marked_tail_limit (A := A) u room.radii (b := marchBound A j b i) ?_
    (fun q => windingSets (q+3)) (fun _ _ hx => winding_size (mem_filter.mp hx).2)
  filter_upwards [eventually_ge_atTop 26] with q hq
  exact (march_bound room he h n hb hj hw i (a := q+3) (by omega)).1

end
end ConformalPhi4.Volume
