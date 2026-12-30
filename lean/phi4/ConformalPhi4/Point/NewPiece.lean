import ConformalPhi4.Point.PartitionCost
import ConformalPhi4.Point.Emit

/-! 非平凡分割中的每一项。合并的分量选一个原有父块作为
后继根。未合并分量保留全套后续估计及尚未扣除的单位项。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {n l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}
variable {p q : ι → Stage A} {ν : Limit.Law} (d : Limit.PointCase F U ν)

variable {Q : Finset (Finset ι)} {e : Finset ι} {K : ℝ}

def gathered (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (p : ι → Stage A)
    (b : Bool) (e : Finset ι) :=
  seqGroup A g m n (fun i => ((p i).out b).seq) e

lemma gathered_eq (g m : ℝ) (n : ℕ) {b c : Bool}
    (h : ∀ j ∈ e, (p j).out b = (p j).out c) :
    gathered A g m n p b e = gathered A g m n p c e := by
  funext a _ X φ
  unfold gathered seqGroup torusGroup
  apply congrFun
  unfold Point.Labels.mixed
  refine coeff_congr fun f hf => ?_
  rw [corners,corners]
  congr 2
  exact sum_congr rfl fun j hj => by dsimp only; rw [h j (hf hj)]

lemma gathered_one (hn : Advance g m n s p q) (hi : i ∈ s) (b : Bool) :
    ((q i).raw b).seq = gathered A g m n p b {i} := by
  rw [(hn.next i hi).advance]
  funext a _
  exact (torusGroup_single a A g m n (fun j => ((p j).out b).seq (a*P.L)) i).symm

structure Portion (g m : ℝ) (n l r : ℕ) (p q : ι → Stage A) (e : Finset ι)
    (i : ι) (b : Bool) (K : ℝ) (z : Stage A) : Prop where
  older : From g m r (n+1) l 1 (q i) z
  price : z.price ≤ K * (total e q * portion q e)
  fixed : 1 < e.card → z.diff = false
  represents : ∀ c, (c = b ∨ ¬ 1 < e.card ∨ ∀ j ∈ e, (q j).diff = false) →
    (z.raw c).seq = gathered A g m n p c e

variable (hp : Ready g m r n (l+1) t s p) (hn : Advance g m n s p q)
    (hq : Ready g m r (n+1) l 1 s q)
include hp hn hq d in
theorem new_piece (he : e ⊆ s) (hi : i ∈ e) (hr : e.card ≤ r) (b : Bool) :
    ∃ z : Stage A, Portion g m n l r p q e i b (piecesCap U C ε r) z := by
  by_cases h : 1 < e.card
  swap
  · have h₁ := one_piece h hi
    subst e
    refine ⟨q i,Or.inl rfl,?_,fun h' => (h h').elim,fun c _ => gathered_one hn (he hi) c⟩
    simp only [total,prod_singleton,portion,if_neg h,mul_one]
    exact le_mul_of_one_le_left (hq.price_pos (he hi)).le (pieces_one A U C r)
  obtain ⟨j,hj,hfee⟩ := hq.group_fee he hi h hr b
  let v := fun k => (p k).out b
  let a := fun k => (q k).cost
  let δ := separation ((q i).site b) ((q j).site b)
  have hd : δ = 0 ∨ BlockGap (cover P.L {(v i).site}) (cover P.L {(v j).site}) δ := by
    unfold δ v
    rw [(hn.next _ (he hi)).place,(hn.next _ (he hj)).place,(hp.valid (he hi)).site_out,
      (hp.valid (he hj)).site_out]
    exact sep_cover ..
  obtain ⟨w,hw,hw',hre,hs⟩ := group_packet d.ctx.ready F.critical d.ready.1 d.ready.2.2.1
    n v (a := a) (fun _ hk => (hp.valid (he hk)).real_out b)
    (fun _ hk => (hn.next _ (he hk)).input b) (fun _ hk => (hq.valid (he hk)).pos)
    hi hi hj hd
  have hpos : 0 < (2:ℝ)^(-δ/2) * (mergeCost U e.card * ∏ k ∈ e, a k) :=
    mul_pos (by positivity) (mul_pos (mergeCost_pos ..) (prod_pos fun _ hk => (hq.valid (he hk)).pos))
  obtain ⟨z,hz,hdiff,hraw,hprice⟩ := carry d.ctx d.ready.1 d.ready.2.2.1 d.region
    (n+1) l r zero_le_one hre (Weighted.of_spare hs) hpos
  refine ⟨z,Or.inr ⟨hdiff,hz,fun c => ⟨b,?_⟩⟩,?_,fun _ => hdiff,?_⟩
  · rw [Stage.site,hraw,hw,(hn.next _ (he hi)).place]
    unfold v
    rw [(hp.valid (he hi)).site_out]
  · rw [hprice]
    have hc := carry_pos A C
    have hj' := mergeCost_pos U e.card
    have h₀ := hq.restrict he
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pieces_le A U C hr)
      (mul_nonneg h₀.total_pos.le (hq.portion_bounds he).1))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hfee (mul_pos hc hj').le)
    simp only [rebate,neg_mul,one_mul,δ,a]
    exact le_of_eq (by ring)
  intro c hc
  rw [hraw,hw']
  change gathered A g m n p b e = _
  rcases hc with rfl|hl|hc
  · rfl
  · exact (hl h).elim
  refine gathered_eq _ _ _ fun k hk => ?_
  have hv := (hp.valid (he hk)).out_eq (((hn.next _ (he hk)).diff.symm).trans (hc k hk))
  cases b <;> cases c <;> simp [hv]

end
end ConformalPhi4.Point
