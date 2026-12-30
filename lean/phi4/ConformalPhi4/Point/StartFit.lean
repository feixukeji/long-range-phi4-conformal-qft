import ConformalPhi4.Point.Schedules

/-! 普通单点从真实裸场开始的整条轨道。 -/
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

open Dynamics.Frame EndPoint Initial FSp Limit.PointCase
variable {R K u : ℝ} {k j : ℕ} {x z : E3} {w : Blk} {sites : Set Blk}
local notation "Δ" => scalingDimension ε
local notation "β" => (P.L:ℝ)^(-scalingDimension ε)
local notation "M" => scalePrice P C ε K

def seed (A : D.Dynamics P ε) (y : Blk) (v : Data A) : Sequence :=
  fun a _ => initialMark a A v y

def oneSeed (A : D.Dynamics P ε) (g m : ℝ) (y : Blk) (x : E3) :=
  seed A y (wickData A g m 0 y x .linear)

include d in
lemma seed_before (hy : y.lev = 0) (v : A.V y) :
    BeforeShift A {y} (seed A y v.val) v.val := by
  have h := bare_before d.ready.1 d.ready.2.2.1 F.critical
    (rep_input hy v) (mem_singleton_self y) 0
  rw [show values (A.representative v) = v.val from rep_eq v] at h
  exact h

def Follows (v : MovingPath F y x) (p : Leaf A g m k a) :=
  p.tracks (anchorAt P.L y k) (v.v k).value

lemma Follows.site {v : MovingPath F y x} {p : Leaf A g m k a} (h : Follows v p) :
    location P x k ∈ cube p.clean.site.pos := by
  rw [h.1]; exact (v.site k).inside

include d in
lemma first_leaf (v : MovingPath F y x) (h : wickPrice P ε .linear ≤ a) :
    ∃ p : Leaf A g m 0 a, Follows v p ∧ p.raw.seq = oneSeed A g m y x := by
  let s := v.site 0
  let z : Packet A := ⟨y,s.lev,s.mark,_,seed_before d s.lev s.mark⟩
  have hr : z.IsReal := s.real
  have hc : Spare z.value a := (linear_spare F s).mono h
  let p : Leaf A g m 0 a := Leaf.start 0 hr hc s.odd
  refine ⟨p,⟨rfl,?_⟩,?_⟩
  · rw [v.initial,MovingState.start_val]; rfl
  change seed A y s.mark.val = _
  rw [s.value]
  rfl

namespace Paths
variable (V : Paths F K)
omit [NeZero P.L] in
lemma start_fee (r : ℕ) (hR : 0 < R) :
    wickPrice P ε .linear ≤ (V.regular r hR).expense 0 := by
  change _ ≤ M * β^0
  rw [pow_zero,mul_one]
  exact V.wick.trans ((le_mul_of_one_le_left V.pos.le one_le_two).trans V.lower)

include d V in
theorem start_fit (r l : ℕ) (hR : 0 < R) (hy : y.lev = 0) (hx : x ∈ cube y.pos)
    (ha : Away P R 0 x sites) :
    ∃ p : Stage A, Stage.Fit g m r 0 l 1 sites p ∧ p.diff = false ∧
      (∀ b, (p.raw b).seq = oneSeed A g m y x) ∧ (∀ b, p.site b = y) ∧
      p.price = absorbCap r * M * R^(-Δ) := by
  let J := V.regular r hR
  let v := V.run y x hy hx
  obtain ⟨p,hp,he⟩ := first_leaf d v (V.start_fee r hR)
  have hs (k : ℕ) (p : J.Layer A g m k) (h : Follows v p) :
      ∃ q : J.Layer A g m (k+1), Follows v q ∧ p.Leads q :=
    follow_move d (v.exact_step k) h (V.enough y x hy hx k)
  have hf := J.simple_fit (ok := fun _ p => Follows v p)
    (fun _ _ h => h.site) hs hp ha l
  exact ⟨J.simple p,hf,rfl,fun _ => he,fun _ => p.place.symm.trans hp.1,rfl⟩

end Paths
end
end ConformalPhi4.Point
