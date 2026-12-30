import ConformalPhi4.Point.Fare

/-! 奇单点在一层上的两个代表。原始输出用于精确的气体分割，
扣过收集差的输出用于标度振幅和下一步。 -/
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

open Dynamics.Frame
variable {R M : ℝ} {x : E3} {sites : Set Blk}

structure Leaf (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (c : ℝ) where
  raw : Packet A
  clean : Packet A
  place : clean.site = raw.site
  rawReal : raw.IsReal
  cleanReal : clean.IsReal
  rawCost : Weighted 1 raw c
  cleanCost : Weighted 1 clean c
  adjustment : Deduction A g m k raw.site (wickPrice P ε .linear) c raw.seq clean.seq False
  odd : Parity A (-1) clean.value.val

namespace Leaf
def start {p : Packet A} (k : ℕ) (hr : p.IsReal) (hb : Spare p.value a)
    (ho : Parity A (-1) p.value.val) : Leaf A g m k a :=
  ⟨p,p,rfl,hr,hr,Weighted.of_spare hb,Weighted.of_spare hb,
    (Deduction.same A g m _ _ _ _).mono le_rfl hb.1,ho⟩

def tracks {k : ℕ} (p : Leaf A g m k a) (y : Blk) (v : A.V y) :=
  p.clean.site = y ∧ p.clean.value.val = v.val

lemma before {k : ℕ} {p : Leaf A g m k a} {v : A.V y} (h : p.tracks y v) :
    BeforeShift A {y} p.clean.seq v.val := by
  rw [← h.2,← h.1]
  exact p.clean.before

def Leads {k : ℕ} (p : Leaf A g m k a) (q : Leaf A g m (k+1) b) :=
  q.raw.site = parentMark P.L p.raw.site ∧ q.raw.seq = seqOne A g m k 0 p.clean.seq ∧
    Anchored.size p.clean.value ≤ b

lemma size {k : ℕ} {p : Leaf A g m k a} {v : A.V y} (h : p.tracks y v) :
    Anchored.size p.clean.value = Anchored.size v := by
  apply (ENNReal.ofReal_eq_ofReal_iff (apply_nonneg _ _) (apply_nonneg _ _)).mp
  rw [Anchored.size_eq,Anchored.size_eq,h.2]

end Leaf

structure Schedule (P : Plan N) where
  rank : ℕ
  power : ℝ
  low : 1/2 ≤ power
  high : power ≤ 2
  amplitude : ℝ
  radius : ℝ
  amp : 0 < amplitude
  pos : 0 < radius

namespace Schedule
variable (J : Schedule P) {k : ℕ}

def expense (k : ℕ) := fund P J.power J.amplitude k
def amount := fare J.rank J.power J.amplitude J.radius
def useAt (k : ℕ) := installment (ratio P J.radius k)
def remains (k : ℕ) := reserve (ratio P J.radius k)

abbrev Layer (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) := Leaf A g m k (J.expense k)

def display (v : Bool → J.Layer A g m k) (out : Bool → Packet A)
    (before after : Bool) : Stage A :=
  ⟨fun b => (v b).raw,fun b => (v b).clean,out,before,after,J.expense k,J.amount,J.useAt k,J.remains k⟩

lemma valid (v : Bool → J.Layer A g m k) (out : Bool → Packet A)
    (before after : Bool)
    (hf : before = false → v true = v false)
    (hs : ∀ b, (out b).site = (v b).raw.site)
    (ha : after = true → before = true)
    (he : before = after → out = fun b => (v b).clean)
    (hj : before ≠ after → (out true).seq = blendSeq (v true).clean.seq (v false).clean.seq (-1) ∧
      out true = out false) (hr : ∀ b, (out b).IsReal) :
    Stage.Valid g m k 1 (J.display v out before after) := by
  exact ⟨fare_pos _ _ J.amp J.pos,installment_pos (ratio_pos P J.pos k),
    installment_le J.pos P k,reserve_le _,fund_pos P _ J.amp k,
    fun h => ⟨congrArg Leaf.raw (hf h),congrArg Leaf.clean (hf h)⟩,
    fun b => (v b).place,hs,ha,he,hj,fun b => (v b).rawReal,fun b => (v b).cleanReal,hr,
    fun b => (v b).rawCost,fun b => (v b).cleanCost,fun b => noScalar (v b).adjustment⟩

lemma protect (v : Bool → J.Layer A g m k) (out : Bool → Packet A)
    (before after : Bool) (x : Bool → E3)
    (h : ∀ b, Away P J.radius k (x b) sites)
    (hc : ∀ b, location P (x b) k ∈ cube (v b).clean.site.pos) :
    Stage.Protected J.rank sites (J.display v out before after) := by
  intro b z hz
  have he := hc b
  rw [(v b).place] at he
  exact fund_bound J.amp J.pos J.low J.high (h b) he hz

def simple (p : J.Layer A g m k) :=
  J.display (fun _ => p) (fun _ => p.clean) false false

lemma simple_valid (p : J.Layer A g m k) : Stage.Valid g m k 1 (J.simple p) :=
  J.valid (fun _ => p) (fun _ => p.clean) false false (fun _ => rfl) (fun _ => p.place) (fun h => h)
    (fun _ => rfl) (fun h => (h rfl).elim) (fun _ => p.cleanReal)

lemma simple_next {p : J.Layer A g m k} {q : J.Layer A g m (k+1)} (h : p.Leads q) :
    Stage.Next g m k (J.simple p) (J.simple q) :=
  ⟨rfl,rfl,installment_step J.pos P k,fun _ => h.1,fun _ => h.2.1,fun _ => h.2.2⟩

theorem simple_fit {ok : ∀ k, J.Layer A g m k → Prop}
    (pos : ∀ k p, ok k p → location P x k ∈ cube p.clean.site.pos)
    (step : ∀ k p, ok k p → ∃ q, ok (k+1) q ∧ p.Leads q)
    {p : J.Layer A g m k} (hp : ok k p) (h : Away P J.radius k x sites) (l : ℕ) :
    Stage.Fit g m J.rank k l 1 sites (J.simple p) := by
  induction l generalizing k p sites
  all_goals
    rw [Stage.Fit]
    refine ⟨J.simple_valid p,J.protect (fun _ => p) (fun _ => p.clean) false false (fun _ => x)
      (fun _ => h) (fun _ => pos k p hp),?_⟩
  case zero => exact fun _ => Or.inl p.odd
  case succ l ih =>
    obtain ⟨q,hq,hn⟩ := step k p hp
    exact ⟨J.simple q,J.simple_next hn,ih hq h.step⟩

end Schedule
end
end ConformalPhi4.Point
