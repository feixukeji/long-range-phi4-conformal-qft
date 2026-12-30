import ConformalPhi4.Point.TorusGroup
import ConformalPhi4.Point.ClusterStart

/-! 全部分割分量的有限体积提升。先在任一角点合计所有活动度，
再作包含排除。因此不仅成对合并，任意高阶的局部代表都一致。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical Point.Labels
local instance (priority := high) manyLiftEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2200000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε}
  {ι : Type} [DecidableEq ι] {s : Finset ι}
  {w : ι → Sequence} {u : ι → Data A} {b : ι → Blk}
  {Y : Finset Blk} {v : Sequence} {k : Data A}

def stepBase (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (k : Data A) :=
  corner A g m n 0 k k 0 1

def groupMark (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (u : ι → Data A) (s : Finset ι) :=
  Point.Labels.mixed (stepBase A g m n) 0 u s

omit [DecidableEq ι] in
theorem readable_sum (hr : ∀ i ∈ s, Readable A (u i)) : Readable A (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact fun _ _ _ _ _ => measurable_const
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hr _ (mem_insert_self ..)).add (ih (fun _ h => hr _ (mem_insert_of_mem h)))

omit [DecidableEq ι] in
theorem agrees_sum (hr : ∀ i ∈ s, Agrees A (w i) (u i)) :
    Agrees A (fun a _ => ∑ i ∈ s, w i a) (∑ i ∈ s, u i) := by
  intro X hX
  filter_upwards [(eventually_all_finset s).mpr (fun i hi => hr i hi _ hX)] with a ha _ φ hp
  simp only [Finset.sum_apply,evalData]
  exact sum_congr rfl fun i hi => ha i hi φ hp

lemma readable_coeff {f : Finset ι → Data A} (h : ∀ t ⊆ s, Readable A (f t)) :
    Readable A (Point.Labels.coeff f s) := by
  induction s using Finset.induction_on generalizing f with
  | empty => rw [coeff_empty]; exact h _ subset_rfl
  | @insert i s hi ih =>
    rw [coeff_insert _ hi]
    exact ih fun t ht => (h _ (insert_subset_insert i ht)).sub (h _ (ht.trans (subset_insert ..)))

theorem group_readable (H : A.Critical g m) (hr : ∀ i ∈ s, Readable A (u i)) (n : ℕ) :
    Readable A (relabelRemainder P.L 0 1 (groupMark A g m n u s)) := by
  apply Readable.relabel
  apply readable_coeff
  intro t ht
  have h := readable_sum (A := A) (s := t) (u := u) (fun i hi => hr i (ht hi))
  simp only [corners,zero_add,stepBase]
  exact h.corner h H n (located_zero ∅).1 _ _

variable [NeZero P.L]
def seqGroup (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (w : ι → Sequence) (s : Finset ι) :
    Sequence := fun a _ => torusGroup a A g m n (fun i => w i (a*P.L)) s

lemma agrees_base (H : A.Critical g m) (n : ℕ) (hv : Agrees A v k)
    (hr : Readable A k) (hs : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], Supported (v a)) :
    Agrees A (fun a _ => torusStep a A g m n (torusK A g m n (a*P.L) + v (a*P.L)))
      (relabelRemainder P.L 0 1 (stepBase A g m n k)) := by
  refine agrees_step (located_zero ∅).1 hv hv _ _ ?_ ?_
  · have ht : Tendsto (fun a : ℕ => a*P.L) atTop atTop :=
      tendsto_atTop_mono (fun a => Nat.le_mul_of_pos_right a P.odd.pos) tendsto_id
    filter_upwards [ht.eventually hs] with a ha _ X hn
    funext φ
    have hk : Supported (inNoise (L := P.L) ε φ (torusK A g m n (a*P.L) + v (a*P.L))) := by
      intro Y hy; funext ζ; simp [inNoise,torusK_supported A g m n Y hy,ha Y hy]
    exact Slice.output_supported _ _ (by exact_mod_cast P.L1) hk X hn
  intro a r _ ha hl hi hm _ Y hy hY φ hp
  have he := hl.subCorners hy hY ha H n hp (located_zero ∅).1 hi hm hr hm hr 0 1
  rw [zero_smul,add_zero,one_smul] at he
  rw [(hl.mono hy).relabel hY]
  exact he

lemma agrees_group (H : A.Critical g m) (n : ℕ)
    (hw : ∀ i ∈ s, BeforeShift A {b i} (w i) (u i)) :
    Agrees A (seqGroup A g m n w s) (relabelRemainder P.L 0 1 (groupMark A g m n u s)) := by
  have hs (i) (hi : i ∈ s) : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], Supported (w i a) := by
    obtain ⟨_,h⟩ := (hw i hi).bound
    filter_upwards [h] with a ha _ using ha.1.2.1
  have h (t) (ht : t ∈ s.powerset) := agrees_base H n
    (agrees_sum (w := w) (u := u) (s := t)
      (fun i hi => (hw i (mem_powerset.mp ht hi)).localEq))
    (readable_sum (A := A) (u := u) (s := t) (fun i hi => (hw i (mem_powerset.mp ht hi)).read))
    (by
      filter_upwards [(eventually_all_finset t).mpr fun i hi => hs i (mem_powerset.mp ht hi)]
        with a ha _ Y hY
      rw [Finset.sum_apply]
      exact sum_eq_zero fun i hi => ha i hi Y hY)
  intro X hX
  filter_upwards [(eventually_all_finset s.powerset).mpr (fun t ht => h t ht _ hX)]
    with a ha _ φ hp
  unfold seqGroup groupMark
  rw [group_eq,← Projection.rename_apply]
  simp only [Point.Labels.mixed,Point.Labels.coeff,corners,zero_add,map_sum,map_zsmul,
    evalData,Finset.sum_apply,Pi.smul_apply]
  exact sum_congr rfl fun t ht => congrArg (((-1:ℤ)^(s \ t).card) • ·) (ha t ht φ hp)

end
end ConformalPhi4.Volume
