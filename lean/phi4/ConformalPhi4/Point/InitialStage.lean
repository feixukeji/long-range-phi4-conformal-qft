import ConformalPhi4.Point.Launch

/-! 起始时已经相接的簇及其同块差分作为一个实合并根处理。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}
variable {n : ℕ} {x z : Fin n → R3} {e f : Finset (Fin n)} {i j : Fin n}
  {ν : Limit.Law} (d : Limit.PointCase F U ν)

open FSp EndPoint Polymer Extraction Dynamics.Frame
variable {hn : 2 ≤ n} {k : ℕ} {K : ℝ}
local notation "Δ" => scalingDimension ε

omit [NeZero P.L] in
lemma group_level (he : e ∈ groupsAt P x) : (root (tile x) e).lev = 0 :=
  (group_poly he).2 _ (root_mem _ (piece_subset (groups_parts ..) he).1)

omit [NeZero P.L] in
lemma group_root (he : e ∈ groupsAt P x) : ∃ j ∈ e, root (tile x) e = tile x j := by
  obtain ⟨j,hj,h⟩ := mem_image.mp (root_mem (tile x) (piece_subset (groups_parts ..) he).1)
  exact ⟨j,hj,h.symm⟩

omit [NeZero P.L] in
lemma start_charge (A : D.Dynamics P ε) (n : ℕ) : clusterTotal A n ≤ startCost A n := by
  unfold startCost; linarith [clusterTotal_nn A n]

variable (he : e ∈ groupsAt P x)
include d he in
theorem initial_packet :
    ∃ w : Packet A, w.site = root (tile x) e ∧ w.seq = material A g m x e ∧
      w.IsReal ∧ Spare w.value (startCost A n) := by
  obtain ⟨p⟩ := start_exists F (b := tile x) (fun _ => rfl) (tile_mem x)
  refine ⟨⟨_,group_level he,_,_,seed_before d (group_level he) (p.v e).val⟩,
    rfl,?_,(p.v e).property,(p.size e he).mono (start_charge ..)⟩
  exact congrArg (seed A _) (p.data e he)

include d he in
lemma initial_admit : Admitted A (material A g m x e) := by
  obtain ⟨w,_,h,_⟩ := initial_packet d he
  rw [← h]; exact w.before.admitted

include d he in
theorem initial_diff (hs : Shift hn x z i) (hi : i ∈ e) (hu : 0 < ‖z i‖)
    (hl : ‖z i‖ < 1/4) :
    ∃ w : Packet A, w.site = root (tile x) e ∧
      w.seq = blendSeq (material A g m x e) (material A g m z e) (-1) ∧
      w.IsReal ∧ Spare w.value (startCost A n * ‖z i‖) := by
  have hb := hs.small_tiles P hl
  have hz (j) : cubes z j ∈ cube (tile x j).pos := by rw [hb]; exact tile_mem ..
  obtain ⟨p⟩ := start_exists F (b := tile x) (fun _ => rfl) (tile_mem x)
  obtain ⟨q⟩ := start_exists F (b := tile x) (fun _ => rfl) hz
  let v := (p.v e).val - (q.v e).val
  have hv := (seed_before d (group_level he) (p.v e).val).minus
    (seed_before d (group_level he) (q.v e).val)
  have hreal : Reality.RealData v.val := (A.realSpace _).sub_mem (p.v e).property (q.v e).property
  have hdist : ‖euclid (cubes x i)-euclid (cubes z i)‖ = ‖z i‖ := by
    change ‖x i-z i‖ = _
    rw [hs.center,zero_sub,norm_neg]
  have hn' : (e.image (tile x)).card ≤ n := card_image_le.trans (by simpa using card_le_univ e)
  have hsp : Spare v (startCost A n * ‖z i‖) := by
    have hd := cluster_difference F (group_poly he) hn' (cubes x) (cubes z)
      (blocksFor (tile x) e) hi (fun j hj => by rw [cubes,cubes,hs.same _ hj])
      (fun j => tile_mem x j) (fun j => hz j) (by rwa [hdist])
    rw [hdist] at hd
    refine ⟨mul_nonneg (startCost_pos ..).le hu.le,?_⟩
    unfold v
    rw [Submodule.coe_sub,p.data _ he,q.data _ he]
    refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold startCost
    nlinarith
  refine ⟨⟨_,group_level he,v,_,hv⟩,rfl,?_,hreal,hsp⟩
  change blendSeq (seed A _ (p.v e).val.val) (seed A _ (q.v e).val.val) (-1) = _
  rw [p.data e he,q.data e he,material,material,← hb]

include d he in
theorem cluster_launch (l : ℕ) (hx : x ∈ Conf (Fin n) R3) (hl : 1 < e.card)
    {a b : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (hab : a ≤ diameterCap n * b)
    {v : Sequence} (h : ∃ w : Packet A, w.site = root (tile x) e ∧
      w.seq = v ∧ w.IsReal ∧ Spare w.value (startCost A n * a)) :
    ∃ p, Launch A g m l x z e
      (atPrice hn Δ (unitPriceAt A C K n) x e * b) False (fun _ => v) p := by
  obtain ⟨w,hw,heq,hr,hs⟩ := h
  obtain ⟨p,hp,hd,hraw,hcost⟩ := carry d.ctx d.ready.1 d.ready.2.2.1 d.region
    0 l n zero_le_one hr (Weighted.of_spare hs) (mul_pos (startCost_pos _ _) ha)
  obtain ⟨j,hj,hr⟩ := group_root he
  exact ⟨p,hp.mono le_rfl (Set.subset_univ _),
    fun b => ⟨j,hj,.inl (by rw [Stage.site,hraw,hw,hr])⟩,
    hcost.le.trans (cluster_pay A C K hn hx he hl hb hab),by simp [hd],fun b => by rw [hraw,heq]⟩

end
end ConformalPhi4.Point
