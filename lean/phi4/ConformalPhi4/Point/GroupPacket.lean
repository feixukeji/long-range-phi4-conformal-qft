import ConformalPhi4.Point.GroupLift

/-! 合并分量的局部表示在任意一个参与的父锚块上成立。
可直接用作下一层输入，不随深度或阶数增加调节子。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical Point.Labels Dynamics
set_option maxHeartbeats 2200000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι}
  {w : ι → Sequence} {u : ι → Data A} {b : ι → Blk}

theorem before_group (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (H : A.Critical g m)
    (n : ℕ) (hw : ∀ i ∈ s, BeforeShift A {b i} (w i) (u i)) {j : ι} (hj : j ∈ s) :
    BeforeShift A {parentMark P.L (b j)} (seqGroup A g m n w s)
      (Projection.toFineLayer P.L (groupMark A g m n u s)) := by
  choose! c hc using fun i hi => (hw i hi).fits.next_bound
  refine ⟨Wick.single_poly _ rfl,group_readable H (fun i hi => (hw i hi).read) n,
    fun X hn _ => relabelRemainder_supported _ X (fun h => hn h.2) _,
    ⟨groupBound P s c,?_⟩,agrees_group H n hw⟩
  filter_upwards [(eventually_all_finset s).mpr hc,eventually_ge_atTop 29] with a hh ha _
  have hx (i) (hi : i ∈ s) := (hh i hi).2 (b i) (mem_singleton_self _)
  refine ⟨group_bound room ha he H n (w := fun i => w i (a*P.L))
    (fun i hi => (hh i hi).1) (fun i hi => ⟨_,hx i hi⟩),?_⟩
  intro y hy
  rw [mem_singleton.mp hy,residue_up]
  exact torusGroup_at A g m n hj (hx j hj)

structure Packet (A : D.Dynamics P ε) where
  site : Blk
  loc : site.lev = 0
  value : A.V site
  seq : Sequence
  before : BeforeShift A {site} seq value.val

namespace Packet
variable {p : ι → Packet A}

def payoff (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (s : Finset ι)
    (p : ι → Packet A) (q : ℕ) :=
  manyPayoff A g m q l n (fun i => (p i).seq (sideAt P.L q l)) s

omit [DecidableEq ι] in
theorem usable (p : ι → Packet A) (s : Finset ι) (l : ℕ) :
    ∀ᶠ q in atTop, Usable (2*P.κ) (fun i => (p i).seq (sideAt P.L q l)) s := by
  have h (i : ι) := (p i).before.fits.eventually_side l
  filter_upwards [(eventually_all_finset s).mpr fun i _ => h i] with q hh i hi
  exact ⟨(hh i hi).1,_,(hh i hi).2 _ (mem_singleton_self _)⟩

lemma bound_end (p : ι → Packet A) (s : Finset ι) (rt : TerminalRoom A) (hc : A.Critical g m)
    (n : ℕ) {c : ℝ} (hb : ∏ i ∈ s, billLimit (p i).value < c) :
    ∀ᶠ q in atTop, ‖payoff A g m n 0 s p q‖ < c := by
  have ht := tendsto_finsetProd s (fun i _ => bill_limit (p i).before)
  filter_upwards [ht.eventually_lt_const hb,usable p s 0,eventually_ge_atTop 26] with q hq hw ha
  exact lt_of_le_of_lt (manyPayoff_end rt hc (by omega : 29 ≤ q+3) n hw) hq

lemma terminal_odd (p : ι → Packet A) (s : Finset ι) (rt : TerminalRoom A) (hc : A.Critical g m)
    (n : ℕ) {i : ι} (hi : i ∈ s) (ho : Parity A (-1) (p i).value.val) :
    Tendsto (payoff A g m n 0 s p) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun c hc' => ?_
  have hh : ∏ j ∈ s, billLimit (p j).value = 0 := prod_eq_zero hi (bill_odd _ ho)
  simpa only [dist_zero_right] using bound_end p s rt hc n (hh.trans_lt hc')

end Packet
end
end ConformalPhi4.Volume
