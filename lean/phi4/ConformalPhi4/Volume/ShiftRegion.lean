import ConformalPhi4.Volume.PeriodPath

/-! Outside the projected anchor the translated and original fields coincide
on entire closed cubes, including shared boundary points. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a] {X B : Finset Blk} {H : Sm} {s : Finset (Site a)}

def Confined (B : Finset Blk) (H : Sm) :=
  ∀ x, (H : E3 → ℝ) x ≠ 0 → ∃ b ∈ B, x ∈ cube b.pos

omit [NeZero a] in
theorem Confined.compact (h : Confined B H) : CompactPath H := by
  have hs : IsCompact (⋃ b ∈ B, cube b.pos) := B.finite_toSet.isCompact_biUnion
    (fun b _ => cube_compact b.pos)
  refine hs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hs.isClosed)
  intro x hx
  obtain ⟨b,hb,hx'⟩ := h x hx
  exact Set.mem_iUnion₂.mpr ⟨b,hb,hx'⟩

omit [NeZero a] in
lemma interior_unique {b : Blk} {y : E3} {t : Grid}
    (hy : y ∈ cubeInterior b) (ht : y ∈ cube t) : b.pos = t := by
  funext i
  have h := hy i (Set.mem_univ _)
  obtain ⟨h₁,h₂⟩ := Set.mem_Ioo.mp h
  obtain ⟨h₃,h₄⟩ := abs_le.mp (mem_cube.mp ht i)
  have hh : |(b.pos i:ℝ) - t i| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hu : |b.pos i - t i| < 1 := by exact_mod_cast hh
  rw [abs_lt] at hu; omega

omit [NeZero a] in
lemma Confined.vanish (h : Confined B H) {b : Grid} (hb : ∀ l ∈ B, b ≠ l.pos) :
    Set.EqOn (H:E3 → ℝ) 0 (cube b) := by
  change Set.EqOn _ _ (cube (block 0 b).pos)
  rw [← closure_cubeInterior (block 0 b)]
  refine Set.EqOn.closure ?_ (sm_cont H) continuous_const
  intro y hy
  change (H:E3 → ℝ) y = 0
  by_contra hn
  obtain ⟨l,hl,ht⟩ := h y hn
  exact hb _ hl (interior_unique hy ht)

lemma wrap_zero (h : Confined B H) {b : Grid} (hb : reduce a b ∉ project a B)
    {y : E3} (hy : y ∈ cube b) :
    (wrap a h.compact : E3 → ℝ) y = 0 := by
  change (∑' z : Grid, (H:E3 → ℝ) (y + move a z)) = 0
  refine (tsum_congr (g := fun _ => (0:ℝ)) fun z => ?_).trans tsum_zero
  have he : reduce a (b + stretch a z) = reduce a b := by
    funext i
    change ((b i + z i * (a:ℤ) : ℤ) : ZMod a) = (b i:ZMod a)
    simp
  have hn (l) (hl : l ∈ B) : b + stretch a z ≠ l.pos :=
    fun hh => hb (by rw [← he,hh]; exact residue_mem_project a hl)
  have ht : y + move a z ∈ cube (b + stretch a z) := by
    refine mem_cube.mpr fun i => ?_
    change |y i + (a:ℝ) * (z i:ℝ) - ((b i + z i * (a:ℤ) : ℤ):ℝ)| ≤ _
    push_cast
    convert mem_cube.mp hy i using 2; ring
  exact h.vanish hn ht

lemma wrap_off (h : Confined B H) (hs : Disjoint (project a B) s) (φ : Sm) :
    observe (region 1 s) (φ + wrap a h.compact) = observe (region 1 s) φ := by
  funext x
  obtain ⟨b,hb,hh⟩ := x.property
  have hy : x.val.ofLp ∈ cube b := mem_cube.mpr fun i => by
    simpa only [Nat.cast_one,one_mul] using hh i
  change (φ:E3 → ℝ) x.val.ofLp + (wrap a h.compact:E3 → ℝ) x.val.ofLp = _
  rw [wrap_zero h (disjoint_left.mp hs.symm hb) hy,add_zero]; rfl

lemma Local.off {K : Activities a} (hk : Local K) (h : Confined B H) (hs : Disjoint (project a B) s)
    (φ : Sm) : K s (φ + wrap a h.compact) = K s φ := by
  obtain ⟨_,_,he⟩ := hk s
  rw [he,Function.comp_apply,Function.comp_apply,wrap_off h hs]

end
end ConformalPhi4.Volume
