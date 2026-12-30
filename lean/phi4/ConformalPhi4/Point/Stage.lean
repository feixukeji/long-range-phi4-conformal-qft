import ConformalPhi4.Point.Expense

/-! 给一根标记安排在剩余层内的费用。每个根只记录自己的标度支出，
和使这些支出合法所需的最小空间间距。两条路径用于移动一个点时
同时记账，进入共同锚块以后按插入的线性合为一条路径。 -/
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
structure Stage (A : D.Dynamics P ε) where
  raw : Bool → Packet A
  clean : Bool → Packet A
  out : Bool → Packet A
  diff : Bool
  after : Bool
  cost : ℝ
  price : ℝ
  used : ℝ
  left : ℝ

namespace Stage
variable {p q : Stage A}

def site (p : Stage A) (b : Bool) := (p.raw b).site
def select (p : Stage A) (pending : Prop) (b : Bool) :=
  if pending then p.raw b else p.clean b

/-- All data needed at the current scale. The losses are charged to the
first merger or scalar emission, before evaluating the rest of the path. -/
structure Valid (g m : ℝ) (n : ℕ) (t : ℝ) (p : Stage A) : Prop where
  positive : 0 < p.price
  active : 0 < p.used
  enough : p.used ≤ p.left
  cap : p.left ≤ 1
  pos : 0 < p.cost
  fixed : p.diff = false → p.raw true = p.raw false ∧ p.clean true = p.clean false
  site_clean : ∀ b, (p.clean b).site = p.site b
  site_out : ∀ b, (p.out b).site = p.site b
  after_le : p.after = true → p.diff = true
  same : p.diff = p.after → p.out = p.clean
  joined : p.diff ≠ p.after → (p.out true).seq =
    blendSeq (p.clean true).seq (p.clean false).seq (-1) ∧ p.out true = p.out false
  real_raw : ∀ b, (p.raw b).IsReal
  real_clean : ∀ b, (p.clean b).IsReal
  real_out : ∀ b, (p.out b).IsReal
  raw_bound : ∀ b, Weighted t (p.raw b) p.cost
  clean_bound : ∀ b, Weighted t (p.clean b) p.cost
  deduct : ∀ b, Deduction A g m n (p.site b) (wickPrice P ε .linear) p.cost
    (p.raw b).seq (p.clean b).seq (p.cost ≤ p.price * p.used)

def Protected (r : ℕ) (others : Set Blk) (p : Stage A) :=
  ∀ b, ∀ z ∈ others, p.cost ≤ p.price * p.used * stretch r (separation (p.site b) z)

def End (p : Stage A) :=
  ∀ b, Parity A (-1) (p.out b).value.val ∨ Anchored.size (p.out b).value ≤ p.price

structure Next (g m : ℝ) (n : ℕ) (p q : Stage A) : Prop where
  diff : q.diff = p.after
  price : q.price = p.price
  budget : p.used + q.left ≤ p.left
  place : ∀ b, q.site b = parentMark P.L (p.site b)
  advance : ∀ b, (q.raw b).seq = seqOne A g m n 0 (p.out b).seq
  input : ∀ b, Anchored.size (p.out b).value ≤ q.cost

def Fit (g m : ℝ) (r : ℕ) : ℕ → ℕ → ℝ → Set Blk → Stage A → Prop
  | n, 0, t, sites, p => Valid g m n t p ∧ Protected r sites p ∧ p.End
  | n, l+1, t, sites, p => Valid g m n t p ∧ Protected r sites p ∧
      ∃ q, Next g m n p q ∧ Fit g m r (n+1) l 1 (parentMark P.L '' sites) q

variable {sites nearby : Set Blk}

theorem Fit.valid (h : Fit g m r n l t sites p) : Valid g m n t p := by
  cases l <;> rw [Fit] at h <;> exact h.1

theorem Fit.protected (h : Fit g m r n l t sites p) : Protected r sites p := by
  cases l <;> rw [Fit] at h <;> exact h.2.1

theorem Fit.next (h : Fit g m r n (l+1) t sites p) :
    ∃ q, Next g m n p q ∧ Fit g m r (n+1) l 1 (parentMark P.L '' sites) q := by
  rw [Fit] at h; exact h.2.2

lemma Valid.mono (h : Valid g m n t p) (ha : a ≤ t) : Valid g m n a p :=
  {h with raw_bound := fun b => ActivityBall.drop (h.raw_bound b) ha
          clean_bound := fun b => ActivityBall.drop (h.clean_bound b) ha}

theorem Fit.mono (h : Fit g m r n l t sites p) (ha : a ≤ t) (hs : nearby ⊆ sites) :
    Fit g m r n l a nearby p := by
  have hp : Protected r nearby p := fun b z hz => h.protected b z (hs hz)
  induction l generalizing n p sites nearby t a with
  | zero =>
    rw [Fit] at h ⊢
    exact ⟨h.1.mono ha,hp,h.2.2⟩
  | succ l ih =>
    obtain ⟨q,hq,hf⟩ := h.next
    rw [Fit]
    exact ⟨h.valid.mono ha,hp,q,hq,ih hf le_rfl (Set.image_mono hs)
      (fun b z hz => hf.protected b z (Set.image_mono hs hz))⟩

lemma Valid.select_bound (h : Valid g m n t p) (v : Prop) (b : Bool) :
    Weighted t (p.select v b) p.cost := by
  by_cases hv : v
  · simpa [select,hv] using h.raw_bound b
  simpa [select,hv] using h.clean_bound b

lemma Valid.select_site (h : Valid g m n t p) (v : Prop) (b : Bool) :
    (p.select v b).site = p.site b := by
  rw [select]; split
  · rfl
  exact h.site_clean _

lemma Valid.select_real (h : Valid g m n t p) (v : Prop) (b : Bool) :
    (p.select v b).IsReal := by
  rw [select]; split
  · exact h.real_raw _
  exact h.real_clean _

lemma Valid.select_eq (h : Valid g m n t p) (hv : p.diff = false) (v : Prop) :
    p.select v true = p.select v false := by
  simp [select,(h.fixed hv).1,(h.fixed hv).2]

lemma Valid.out_eq (h : Valid g m n t p) (hv : p.after = false) : p.out true = p.out false := by
  by_cases hd : p.diff = p.after
  · rw [h.same hd]; exact (h.fixed (hd.trans hv)).2
  exact (h.joined hd).2

end Stage

end
end ConformalPhi4.Point
