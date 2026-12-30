import ConformalPhi4.Point.GroupPrice

/-! 合并活动度同时是实的锚定向量和有限体积的局部代表。
距离因子可取任意一对参与合并的根，输出锚块可独立选择。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics Classical Point.Labels EndPoint
open BMS.Reality Projection
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {ι : Type} [DecidableEq ι]
  {s : Finset ι} {U : PairPlan P} {b : ι → Blk} {a : ι → ℝ} {i j l : ι}

lemma real_coeff {w : Finset ι → Data A} (hw : ∀ t ⊆ s, RealData (w t)) :
    RealData (Point.Labels.coeff w s) := by
  induction s using Finset.induction_on generalizing w with
  | empty => rw [coeff_empty]; exact hw _ subset_rfl
  | @insert i s hi ih =>
    rw [coeff_insert _ hi]
    refine ih fun t ht X φ => ?_
    simp only [Pi.sub_apply,map_sub,hw _ (insert_subset_insert i ht) X φ,hw _ (ht.trans (subset_insert ..)) X φ]

lemma group_real (H : A.Critical g m) (n : ℕ) (v : ∀ i, A.V (b i))
    (hr : ∀ i ∈ s, RealData (v i).val) :
    RealData (groupMark A g m n (markValues v) s) := by
  refine real_coeff (A := A) fun t ht => ?_
  have hh : RealData (∑ i ∈ t, (v i).val) := by
    intro X φ
    simp only [Finset.sum_apply,map_sum]
    exact sum_congr rfl fun i hi => hr i (ht hi) X φ
  simp only [corners,zero_add,markValues]
  exact corner_real H hh hh (map_zero _) (map_one _) n 0

lemma group_anchor (R : U.Ready D ε) (H : A.Critical g m) (n : ℕ)
    (v : ∀ i, A.V (b i)) (hl : l ∈ s) :
    AtMark A 0 {parentMark P.L (b l)}
      (toFineLayer P.L (groupMark A g m n (markValues v) s)) := by
  have hh := group_carries v n R H hl hl
  rw [union_self] at hh
  have ht := Initial.relabel_support hh
  rw [Initial.nextRegion,cover,image_singleton,image_singleton] at ht
  exact ht

theorem group_vector (R : U.Ready D ε) (H : A.Critical g m) (n : ℕ)
    (v : ∀ i, A.V (b i)) (hr : ∀ i ∈ s, RealData (v i).val)
    (hv : ∀ i ∈ s, Anchored.size (v i) ≤ a i) (ha : ∀ i ∈ s, 0 < a i)
    (hl : l ∈ s) (hi : i ∈ s) (hj : j ∈ s) {d : ℝ}
    (hd : d = 0 ∨ BlockGap (cover P.L {b i}) (cover P.L {b j}) d) :
    ∃ t : RealAt A (parentMark P.L (b l)),
      t.val.val = toFineLayer P.L (groupMark A g m n (markValues v) s) ∧
      Spare t.val ((2:ℝ)^(-d/2) * (mergeCost U s.card * ∏ j ∈ s, a j)) := by
  have hs := group_decay v n R H hv ha hi hj hd
  have hn := mul_nonneg (by positivity : (0:ℝ) ≤ 2^(-d/2:ℝ))
    (mul_nonneg (mergeCost_pos U s.card).le (prod_nonneg fun j h => (ha j h).le))
  have h₀ := (polymerNorm_weight_mono (L := P.L) (i := 0) zero_le_one
    (fun X => fieldNorm A.S.rg.h P.κ
      (toFineLayer P.L (groupMark A g m n (markValues v) s) X))).trans hs
  obtain ⟨t,ht,_⟩ := real_vector hn hn (group_anchor R H n v hl) (mem_singleton_self _)
    (group_real H n v hr).relabel h₀ ((PairPlan.mixed_le R.mode _).trans h₀)
  exact ⟨t,ht,hn,by rw [ht]; exact hs⟩

variable [NeZero P.L]

def Packet.IsReal (p : Packet A) := RealData p.value.val

theorem group_packet (R : U.Ready D ε) (H : A.Critical g m) (room : MarkRoom A)
    (he : P.A*ε ≤ P.cL) (n : ℕ) (p : ι → Packet A)
    (hr : ∀ i ∈ s, (p i).IsReal) (hv : ∀ i ∈ s, Anchored.size (p i).value ≤ a i)
    (ha : ∀ i ∈ s, 0 < a i)
    (hl : l ∈ s) (hi : i ∈ s) (hj : j ∈ s) {d : ℝ}
    (hd : d = 0 ∨ BlockGap (cover P.L {(p i).site}) (cover P.L {(p j).site}) d) :
    ∃ t : Packet A, t.site = parentMark P.L (p l).site ∧
      t.seq = seqGroup A g m n (fun i => (p i).seq) s ∧ t.IsReal ∧
      Spare t.value ((2:ℝ)^(-d/2) * (mergeCost U s.card * ∏ j ∈ s, a j)) := by
  obtain ⟨t,ht,hs⟩ := group_vector R H n (b := fun i => (p i).site) (fun i => (p i).value)
    hr hv ha hl hi hj hd
  have hh := before_group room he H n (s := s) (b := fun i => (p i).site)
    (w := fun i => (p i).seq) (u := fun i => (p i).value.val) (fun i _ => (p i).before) hl
  refine ⟨⟨_,rfl,t.val,seqGroup A g m n (fun i => (p i).seq) s,?_⟩,rfl,rfl,t.property,hs⟩
  rw [ht]
  exact hh

end
end ConformalPhi4.Volume
