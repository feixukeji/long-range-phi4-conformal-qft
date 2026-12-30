import ConformalPhi4.Point.Leaf

/-! 移动一个点。相遇前分开推进，在相遇层完成两边全部收集
以后再相减。合并后首层只需知道差分的大小，无须在相遇层
再对相减所得的新标记施加权重。 -/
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

namespace Schedule
variable (J : Schedule P) {k j : ℕ} {x : Bool → E3} {sites : Set Blk}

def twin (v : Bool → J.Layer A g m k) :=
  J.display v (fun b => (v b).clean) true true

lemma twin_valid (v : Bool → J.Layer A g m k) : Stage.Valid g m k 1 (J.twin v) :=
  J.valid v _ true true (fun h => by contradiction) (fun b => (v b).place)
    (fun _ => rfl) (fun _ => rfl) (fun h => (h rfl).elim) (fun b => (v b).cleanReal)

def Starts (v : Bool → J.Layer A g m k) (s : Stage A) :=
  s.diff = true ∧ s.raw = (fun b => (v b).raw) ∧
    s.price = J.amount ∧ s.cost = J.expense k ∧ s.left = J.remains k

lemma next_twin {v : Bool → J.Layer A g m k} {w : Bool → J.Layer A g m (k+1)}
    {q : Stage A} (hw : ∀ b, (v b).Leads (w b)) (hq : J.Starts w q) :
    Stage.Next g m k (J.twin v) q := by
  obtain ⟨hd,hr,hp,hc,hl⟩ := hq
  refine ⟨hd,hp,?_,?_,?_,?_⟩
  · rw [hl]; exact installment_step J.pos P k
  · intro b; rw [Stage.site,hr]; exact (hw b).1
  · intro b; rw [hr]; exact (hw b).2.1
  intro b; rw [hc]; exact (hw b).2.2

def Continue (g m : ℝ) (k : ℕ) (x : E3) (z : Packet A) :=
  ∀ sites, Away P J.radius k x sites → ∀ l : ℕ, ∃ p : J.Layer A g m (k+1),
    p.raw.site = parentMark P.L z.site ∧ p.raw.seq = seqOne A g m k 0 z.seq ∧
      Anchored.size z.value ≤ J.expense (k+1) ∧
      Stage.Fit g m J.rank (k+1) l 1 (parentMark P.L '' sites) (J.simple p)

def Joinable (x : E3) (v : Bool → J.Layer A g m k) :=
  ∃ z : Packet A, z.IsReal ∧ Parity A (-1) z.value.val ∧
    (∀ b, z.site = (v b).raw.site) ∧
    z.seq = blendSeq (v true).clean.seq (v false).clean.seq (-1) ∧
    J.Continue g m k x z

lemma meet {v : Bool → J.Layer A g m k} (h : ∀ b, Away P J.radius k (x b) sites)
    (hc : ∀ b, location P (x b) k ∈ cube (v b).clean.site.pos)
    (hj : J.Joinable (x true) v) (l : ℕ) :
    ∃ p, J.Starts v p ∧ Stage.Fit g m J.rank k l 1 sites p := by
  obtain ⟨z,hr,ho,hs,he,ht⟩ := hj
  let p := J.display v (fun _ => z) true false
  have hv : Stage.Valid g m k 1 p := J.valid v (fun _ => z) true false
    (fun h => by contradiction) hs (fun _ => rfl) (fun h => by contradiction)
    (fun _ => ⟨he,rfl⟩) (fun _ => hr)
  have hd := J.protect v (fun _ => z) true false x h hc
  refine ⟨p,⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  cases l with
  | zero => rw [Stage.Fit]; exact ⟨hv,hd,fun _ => Or.inl ho⟩
  | succ l =>
    obtain ⟨q,hq,hu,hc,hf⟩ := ht sites (h true) l
    rw [Stage.Fit]
    exact ⟨hv,hd,J.simple q,⟨rfl,rfl,installment_step J.pos P k,
      fun b => hq.trans (congrArg _ (hs b)),fun _ => hu,fun _ => hc⟩,hf⟩

theorem pair_fit {ok : ∀ k, (Bool → J.Layer A g m k) → Prop}
    (pos : ∀ k v, ok k v → ∀ b, location P (x b) k ∈ cube (v b).clean.site.pos)
    (step : ∀ k v, ok k v → k < j → ∃ w, ok (k+1) w ∧ ∀ b, (v b).Leads (w b))
    (stop : ∀ v, ok j v → J.Joinable (x true) v)
    {v : Bool → J.Layer A g m k} (hv : ok k v) (hk : k ≤ j)
    (h : ∀ b, Away P J.radius k (x b) sites) (l : ℕ) :
    ∃ p, J.Starts v p ∧ Stage.Fit g m J.rank k l 1 sites p := by
  induction l generalizing k v sites
  all_goals
    rcases hk.eq_or_lt with rfl|hlt
    · exact J.meet h (pos _ _ hv) (stop v hv) _
    refine ⟨J.twin v,⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
    rw [Stage.Fit]
    refine ⟨J.twin_valid v,J.protect v (fun b => (v b).clean) true true x h (pos _ _ hv),?_⟩
  case zero => exact fun b => Or.inl (v b).odd
  case succ l ih =>
    obtain ⟨w,hw,he⟩ := step _ _ hv hlt
    obtain ⟨q,hq,hf⟩ := ih hw hlt (fun b => (h b).step)
    exact ⟨q,J.next_twin he hq,hf⟩

end Schedule
end
end ConformalPhi4.Point
