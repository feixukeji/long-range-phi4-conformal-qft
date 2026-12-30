import ConformalPhi4.Volume.ShiftSeeds

/-! Move the shift onto the distinguished factors. In the two-mark case,
the part already touching the unit anchor contributes a single mark. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a] {B : Finset Blk} {H : Sm}
open Polymer Extraction Ins Cluster FluctuationLaw
local instance (priority := high) seedSplitEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (h : Confined B H) (φ : Sm)

include h in
lemma off_ratio {X : Finset (Site a)} (hb : project a B ⊆ X) :
    gOut Adj univ (siteWeight a A g m n (φ+wrap a h.compact))
      (atField (torusK A g m n a) (φ+wrap a h.compact)) X =
    gOut Adj univ (siteWeight a A g m n φ) (atField (torusK A g m n a) φ) X := by
  refine gOut_congr adj_refl ?_ fun Y _ hd =>
    (torusK_local A g m n).off h (Disjoint.mono_left hb hd) φ
  intro i _ hi
  have he : Disjoint (project a B) {i} := disjoint_singleton_right.mpr fun hm => hi (hb hm)
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe (region 1 {i})) inferInstance
  have hm := (sees_self {i}).bare (quartic A g m n) (massTerm A g m n)
    (D.P (scalingDimension ε) 0 1 0) (mem_singleton_self i)
  obtain ⟨f,_,hf⟩ := hm.exists_eq_measurable_comp
  exact (congrFun hf (φ + wrap a h.compact)).trans
    ((congrArg f (wrap_off h he φ)).trans (congrFun hf φ).symm)

lemma unit_at (B : Finset Blk) :
    unitA Adj univ (siteWeight a A g m n φ) (atField (torusK A g m n a) φ) (project a B) =
      atField (unitSeed A g m n B a) φ :=
  funext fun X => unit_local (subset_univ X) _ _ _

include h in
theorem split_single (j : E3 → ℝ) :
    Complex.exp (smearSource j φ : ℂ) * density₀ a A g m n (φ+wrap a h.compact) =
    density₁ a A g m n j (shifted h.compact (unitSeed A g m n B) a) φ := by
  rw [density₁,density₀,← unit _ _ (project a B),unit_at]
  refine congrArg (_ * ·) (sum_congr rfl fun X _ => ?_)
  by_cases hb : project a B ⊆ X
  · exact congrArg (_ * ·) (off_ratio A g m n h φ hb)
  have hz : unitSeed A g m n B a X (φ+wrap a h.compact) = 0 :=
    by_contra fun hn => hb (unit_contains hn)
  simp only [atField,shifted,hz,zero_mul]

include h in
theorem split_pair (j : E3 → ℝ) (w : Sequence) :
    Complex.exp (smearSource j φ : ℂ) * density₁ a A g m n 0 (w a) (φ+wrap a h.compact) =
    density₂ a A g m n j (shifted h.compact (unitSeed A g m n B) a)
        (shifted h.compact w a) φ +
      density₁ a A g m n j (shifted h.compact (joinSeed A g m n B w) a) φ := by
  have hz : smearSource 0 (φ+wrap a h.compact) = 0 := by simp [smearSource]
  rw [density₁,hz,Complex.ofReal_zero,Complex.exp_zero,one_mul,Marked,
    contact_split adj_refl (fun _ _ => adj_symm) (subset_univ (project a B)),unit_at,
    density₂,density₁,← mul_add]
  refine congrArg (_ * ·) (congrArg₂ (· + ·) ?_ ?_)
  · refine sum_congr rfl fun Y _ => congrArg (_ * ·) (sum_congr rfl fun X _ => ?_)
    by_cases hb : project a B ⊆ X
    · exact congrArg (_ * ·) (off_ratio A g m n h φ (hb.trans subset_union_right))
    have hz' : unitSeed A g m n B a X (φ+wrap a h.compact) = 0 :=
      by_contra fun hn => hb (unit_contains hn)
    simp only [atField,shifted,hz',zero_mul]
  refine sum_congr rfl fun X _ => ?_
  by_cases hb : project a B ⊆ X
  · exact congrArg (_ * ·) (off_ratio A g m n h φ hb)
  have hz' : joinSeed A g m n B w a X (φ+wrap a h.compact) = 0 :=
    by_contra fun hn => hb (join_contains hn)
  change joinSeed A g m n B w a X (φ+wrap a h.compact) * _ =
    joinSeed A g m n B w a X (φ+wrap a h.compact) * _
  rw [hz',zero_mul,zero_mul]

end
end ConformalPhi4.Volume
