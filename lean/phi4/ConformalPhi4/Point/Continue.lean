import ConformalPhi4.Point.StartFit

/-! 相遇后差分的实际自由轨道。 -/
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

variable {J : Schedule P} {v : ℕ → A.RealV}

structure Fast (F : Dynamics.Frame A g m C H) (J : Schedule P)
    (k : ℕ) (v : ℕ → A.RealV) : Prop where
  step : ∀ j, k ≤ j → v (j+1) = F.freeR j (v j)
  sign : ∀ j, k ≤ j → oddMark (v j)
  cost : ∀ j, k ≤ j → Anchored.size (v j).val ≤ J.expense (j+1) ∧
    2*C*Anchored.size (v j).val ≤ J.expense (j+1)

include d in
lemma Fast.fit (h : Fast F J k v) (hj : k ≤ j) {p : J.Layer A g m j}
    (hp : p.tracks Δ₀ (v j).val) (ha : Away P J.radius j 0 sites) (l : ℕ) :
    Stage.Fit g m J.rank j l 1 sites (J.simple p) := by
  refine J.simple_fit (ok := fun i p => k ≤ i ∧ p.tracks Δ₀ (v i).val)
    ?_ (centered_follow d h.step h.sign h.cost) ⟨hj,hp⟩ ha l
  intro i q hq
  rw [hq.2.1,location_eq,smul_zero]
  exact Projection.origin_cube

include d in
lemma Fast.continues (h : Fast F J k v) {p : Packet A}
    (hp : p.site = Δ₀) (he : p.value.val = (v k).val.val) :
    J.Continue g m k 0 p := by
  intro sites ha l
  have ho := h.sign (k+1) (Nat.le_succ k)
  have hv := h.step k le_rfl
  rw [hv] at ho
  obtain ⟨q,hq,h₁,h₂,h₃⟩ := free_center d (v k) hp he ho (h.cost k le_rfl).1 (h.cost k le_rfl).2
  rw [← hv] at hq
  exact ⟨q,h₁,h₂,h₃,h.fit d (Nat.le_succ k) hq ha.step l⟩

def difference (p : MovingPath F Δ₀ 0) (q : MovingPath F y x)
    (h : anchorAt P.L y k = Δ₀) (j : ℕ) : A.RealV :=
  atCenter p (stays_center (Limit.anchor_origin P k) (j-k)) -
    atCenter q (stays_center h (j-k))

variable {p₁ : MovingPath F Δ₀ 0} {p₂ : MovingPath F y x}
    {e : anchorAt P.L y k = Δ₀}

omit [NeZero P.L] in
lemma difference_add (p : MovingPath F Δ₀ 0) (q : MovingPath F y x)
    (h : anchorAt P.L y k = Δ₀) (i : ℕ) :
    difference p q h (k+i) = atCenter p (stays_center (Limit.anchor_origin P k) i) -
      atCenter q (stays_center h i) := by
  exact congrArg (fun j => atCenter p (stays_center (Limit.anchor_origin P k) j) -
    atCenter q (stays_center h j)) (Nat.add_sub_cancel_left k i)

omit [NeZero P.L] in
lemma difference_data (p : MovingPath F Δ₀ 0) (q : MovingPath F y x)
    (h : anchorAt P.L y k = Δ₀) :
    (difference p q h k).val.val = (p.v k).value.val - (q.v k).value.val := by
  rw [show difference p q h k = _ from difference_add p q h 0,Submodule.coe_sub,Submodule.coe_sub,center_value,center_value]
  rfl

omit [NeZero P.L] in
lemma difference_fast (ht : ∀ i,
    let a := amplitudeSize p₁ p₂ (Limit.anchor_origin P k) e i
    a ≤ J.expense (k+i+1) ∧ 2*C*a ≤ J.expense (k+i+1)) :
    Fast F J k (difference p₁ p₂ e) := by
  constructor
  · intro j hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_assoc k i 1,difference_add,difference_add,
      center_step p₁ (stays_center (Limit.anchor_origin P k) i),
      center_step p₂ (stays_center e i)]
    have lin {E : Type} [AddCommGroup E] [Module ℝ E] (T : E →ₗ[ℝ] E) (a b : E) :
        T (a-b) = T a - T b := map_sub T a b
    with_reducible exact (lin (E := A.RealV) (F.freeR (k+i)) _ _).symm
  · intro j hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [difference_add]
    simpa only [one_smul] using (center_odd p₁ (stays_center (Limit.anchor_origin P k) i)).sub_smul
      (center_odd p₂ (stays_center e i)) 1
  intro j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [difference_add]
  exact ht i

lemma Follows.center {p : MovingPath F y x} {q : Leaf A g m k a}
    (hq : Follows p q) (he : anchorAt P.L y k = Δ₀) :
    BeforeShift A {Δ₀} q.clean.seq (p.v k).value.val := by
  have hh := q.clean.before
  rw [hq.2,hq.1,show ({anchorAt P.L y k} : Finset Blk) = {Δ₀} by rw [he]] at hh
  exact hh

include d in
lemma join_diff {w : Bool → J.Layer A g m k} (h₁ : Follows p₁ (w true))
    (h₂ : Follows p₂ (w false)) (hf : Fast F J k (difference p₁ p₂ e)) :
    J.Joinable 0 w := by
  let v := difference p₁ p₂ e k
  have hw := (h₁.center (Limit.anchor_origin P k)).minus (h₂.center e)
  rw [← difference_data p₁ p₂ e] at hw
  let z : Packet A := ⟨_,rfl,v.val,_,hw⟩
  refine ⟨z,v.property,hf.sign k le_rfl,?_,rfl,hf.continues d rfl rfl⟩
  intro b
  rw [← (w b).place]
  cases b
  · exact (h₂.1.trans e).symm
  exact (h₁.1.trans (Limit.anchor_origin ..)).symm

end
end ConformalPhi4.Point
