import ConformalPhi4.WardBlockDecay

/-! Finite lattice distance controlled by connected supports. The
argument also applies when the support winds around the torus. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
local instance (priority := high) indexEq (a : ℕ) : DecidableEq (Site a) := Classical.typeDecidableEq _
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Cluster
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {a L r : ℕ} [NeZero a] [NeZero L] {i : Site a} {x : Site (a*L)}

omit [NeZero a] in
lemma near_mono {s : ℕ} (h : r ≤ s) : chart a r ⊆ chart a s :=
  image_mono _ fun _ hx => mem_box.mpr fun j => (mem_box.mp hx j).trans (by exact_mod_cast h)

lemma near_all (h : a ≤ r) (i : Site a) : i ∈ chart a r := by
  refine mem_image.mpr ⟨rep i,mem_box.mpr fun j => ?_,reduce_rep _⟩
  simp only [Pi.zero_apply,sub_zero,rep,abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast (i j).val_lt.le.trans h

lemma near_conn {X : Finset (Site a)} (hc : Conn Adj X)
    (ho : (0:Site a) ∈ X) (hi : i ∈ X) :
    i ∈ chart a (4*X.card+6) := by
  by_cases ha : a ≤ 4*X.card+6
  · exact near_all ha _
  have hz : residue a (block 0 0) = 0 := by ext j; simp [residue,block,reduce]
  obtain ⟨Y,hY,he⟩ := short_window (y := block 0 0) (r := 0) (s := 2*X.card+2)
    (window_iff.mpr ⟨rfl,by simp [block]⟩) (by omega) (by omega : 2*(2*X.card+2)+2 ≤ a)
    hc (hz.symm ▸ ho)
  exact near_mono (by omega : 2*X.card+2 ≤ 4*X.card+6)
    (chart_contains a (mem_powerset.mp hY) (he.symm ▸ hi))

lemma near_child (ho : Odd L) (hr : 1 ≤ r) (hp : parent a L x ∈ chart a r) :
    x ∈ chart (a*L) (r*(2*L)) := by
  obtain ⟨z,hz,he⟩ := mem_image.mp hp
  let f := fun _ : Site a => z
  have hl : Lift {parent a L x} f := by
    refine ⟨fun i hi => ?_,fun _ _ _ _ _ => Lattice.touch_refl _⟩
    rw [mem_singleton.mp hi]; exact he
  have hu := child_section hl (x := x) (mem_child_chart.mpr (mem_singleton_self _))
  refine mem_image.mpr ⟨_,mem_box.mpr fun j => ?_,hu⟩
  have hb : 2 * |childLift L f x j - (L:ℤ)*z j| ≤ (L:ℤ)-1 := by
    change 2 * |childLift L f x j - (L:ℤ)* f (parent a L x) j| ≤ (L:ℤ)-1
    rw [← par_childLift (L := L) f x]; exact par_bound ho _
  have hv : |z j| ≤ (r:ℤ) := by simpa using mem_box.mp hz j
  have hw := mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg L)
  have ht := abs_add_le (childLift L f x j - L*z j) (L*z j)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (Int.natCast_nonneg L)] at ht
  rw [Pi.zero_apply,sub_zero]
  push_cast
  have : (1:ℤ) ≤ r := by omega
  nlinarith [(Int.natCast_nonneg L)]

omit [NeZero a] in
lemma near_last {q : ℕ} (ho : Odd L) (hr : 1 ≤ r) (l : ℕ) (y : Site (sideAt L q l))
    (hy : lastSite L q l y ∈ chart (q+3) r) :
    y ∈ chart (sideAt L q l) (r*(2*L)^l) := by
  induction l with
  | zero => rw [pow_zero,mul_one]; exact hy
  | succ l ih =>
    rw [pow_succ,← mul_assoc]
    exact near_child ho (Nat.one_le_iff_ne_zero.mpr (by have := ho.pos; positivity))
      (ih _ hy)

lemma near_up (ho : Odd L) (hr : 1 ≤ r) (n : ℕ) (y : Site (longSide L a n))
    (hy : upSite L a n y ∈ chart a r) :
    y ∈ chart (longSide L a n) (r*(2*L)^n) := by
  induction n with
  | zero => rw [pow_zero,mul_one]; exact hy
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact near_child ho (Nat.one_le_iff_ne_zero.mpr (by have := ho.pos; positivity))
      (ih _ hy)

lemma last_origin (L : ℕ) [NeZero L] (q l : ℕ) :
    lastSite L q l 0 = 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hz : parent (sideAt L q l) L 0 = 0 := by
      have h := parent_reduce (a := sideAt L q l) (L := L) (fun i => (L:ℤ)*(0:Grid) i)
      rw [par_mul (NeZero.pos L)] at h
      have hm (a : ℕ) : reduce a (0:Grid) = 0 := by ext; simp [reduce]
      rw [show (fun i => (L:ℤ)*(0:Grid) i) = 0 from by ext; simp, hm,hm] at h
      exact h
    exact (congrArg (lastSite L q l) hz).trans ih

def shellIndex (a M : ℕ) [NeZero a] (i : Site a) : ℕ :=
  Nat.find (show ∃ d, i ∈ chart a ((4*d+6)*(M+1)) from
    ⟨a,near_all (by nlinarith) _⟩)

lemma shellIndex_spec (M : ℕ) (i : Site a) :
    i ∈ chart a ((4*shellIndex a M i+6)*(M+1)) := by unfold shellIndex; exact Nat.find_spec (p := fun d => i ∈ chart a ((4*d+6)*(M+1))) _

lemma shellIndex_spans {q : ℕ} (ho : Odd L) (l n : ℕ) (y : Site (longSide L (sideAt L q l) n)) :
    Spans 0 (lastSite L q l (upSite L (sideAt L q l) n y))
      (shellIndex _ ((2*L)^(l+n)) y) := by
  intro X hX ho' hy
  have h := near_last ho (by omega : 1 ≤ 4*X.card+6) l _ (near_conn hX ho' hy)
  have : 0 < L := ho.pos
  have ht := near_up ho (show 1 ≤ (4*X.card+6)*(2*L)^l by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)) n y h
  rw [mul_assoc,← pow_add] at ht
  refine Nat.find_min' _ (near_mono ?_ ht)
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

end
end ConformalPhi4.Volume
