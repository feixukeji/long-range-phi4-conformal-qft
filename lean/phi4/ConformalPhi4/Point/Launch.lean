import ConformalPhi4.Point.ClusterPrice
import ConformalPhi4.Point.Spacing

/-! 给初始分割的每个分量装入一条轨道。移动点的额外因子
只出现在包含该点的唯一分量。 -/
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

structure Launch (A : D.Dynamics P ε) (g m : ℝ) (l : ℕ) (x z : Fin n → R3)
    (e : Finset (Fin n)) (B : ℝ) (diff : Prop) (f : Bool → Sequence) (p : Stage A) : Prop where
  fit : Stage.Fit g m n 0 l 1 (neighbors x z e) p
  site : ∀ b, ∃ j ∈ e, p.site b = tile x j ∨ p.site b = tile z j
  price : p.price ≤ B
  flag : p.diff = true ↔ diff
  seq : ∀ b, (p.raw b).seq = f b

variable {p : Finset (Fin n) → Stage A} {Y : Finset (Fin n) → ℝ}
  {flip : Prop} {f₀ : Bool → Finset (Fin n) → Sequence}

omit [NeZero P.L] in
lemma disjoint_groups (h : e ∈ groupsAt P x) (hf : f ∈ groupsAt P x) (hne : e ≠ f)
    (hi : i ∈ e) : i ∉ f :=
  fun h' => hne (pieces_separate (groups_parts P x) h hf hi h')

theorem ready_launch (hp : ∀ e ∈ groupsAt P x,
    Launch A g m l x z e (Y e) (flip ∧ i ∈ e) (fun b => f₀ b e) (p e)) :
    Ready g m n 0 l 1 (groupsAt P x) p ∧ (changed (groupsAt P x) p ↔ flip) := by
  refine ⟨⟨fun e he => (hp _ he).fit.mono le_rfl ?_,?_⟩,?_⟩
  · rintro y ⟨f,hf,hne,b,rfl⟩
    obtain ⟨j,hj,h⟩ := (hp _ hf).site b
    exact ⟨j,disjoint_groups hf he hne hj,h⟩
  · intro e he f hf h₁ h₂
    exact pieces_separate (groups_parts P x) he hf
      (((hp _ he).flag.mp h₁).2) (((hp _ hf).flag.mp h₂).2)
  constructor
  · rintro ⟨e,he,hv⟩
    exact ((hp _ he).flag.mp hv).1
  intro hf
  obtain ⟨e,he,hi⟩ := group_has P x i
  exact ⟨e,he,(hp _ he).flag.mpr ⟨hf,hi⟩⟩

omit [NeZero P.L] in
lemma group_bonus (P : Plan N) (x : Fin n → R3) (i : Fin n) (a : ℝ) :
    (∏ e ∈ groupsAt P x, if i ∈ e then a else 1) = a := by
  obtain ⟨e,he,hi⟩ := group_has P x i
  rw [prod_eq_single_of_mem e he (fun f hf hn => if_neg (disjoint_groups he hf (Ne.symm hn) hi)),
    if_pos hi]

def atPrice (hn : 2 ≤ n) (δ B : ℝ) (x : Fin n → R3) (e : Finset (Fin n)) :=
  B * weightAtPoints hn δ x e

lemma start_total (h : Ready g m n 0 l 1 (groupsAt P x) p)
    (hx : x ∈ Conf (Fin n) R3) {δ B : ℝ} (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hp : ∀ e ∈ groupsAt P x, (p e).price ≤
      atPrice hn δ B x e * (if i ∈ e then a else 1)) :
    total (groupsAt P x) p ≤ B^n * weightAtPoints hn δ x univ * a := by
  refine (prod_le_prod (fun _ he => (h.price_pos he).le) hp).trans ?_
  rw [prod_mul_distrib,group_bonus]
  unfold atPrice weightAtPoints
  rw [prod_mul_distrib,prod_const,product_of_parts (groups_parts P x)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hB (groups_card P x)) (points_pos hn δ hx univ).le) ha

def PriceBound (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (K : ℝ) :=
  ∀ {κ : Type} [DecidableEq κ] {s : Finset κ} {p : κ → Stage A} {l},
    s.card ≤ n → Ready g m n 0 l 1 s p →
    ‖due A g m 0 l s p (fun _ => True)‖ ≤ K * total s p

include d in
lemma prices_exist (n : ℕ) : ∃ D > 0, PriceBound A g m n D := by
  obtain ⟨K,hK,h⟩ := read_bound d n
  refine ⟨K+1,by positivity,?_⟩
  intro κ _ s p l hn hs
  exact (h hn hs).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.total_pos.le)

lemma launch_all {B L : ℝ} (hL : 0 < L) (h : PriceBound A g m n L)
    (hx : x ∈ Conf (Fin n) R3) (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hs : ∀ e ∈ groupsAt P x, ∃ p, Launch A g m l x z e
      (atPrice hn Δ B x e * (if i ∈ e then a else 1)) (flip ∧ i ∈ e) (fun b => f₀ b e) p) :
    ‖readPair flip (fun b => readMany A g m 0 l (groupsAt P x) (f₀ b))‖ ≤
      densityBound hn Δ (L * B^n) x * a := by
  obtain ⟨e,he,_⟩ := group_has P x i
  let _ : Nonempty (Stage A) := (hs e he).nonempty
  choose! p hp using fun e he => hs e he
  obtain ⟨hr,hc⟩ := ready_launch hp
  have heq : due A g m 0 l (groupsAt P x) p (fun _ => True) =
      readPair flip (fun b => readMany A g m 0 l (groupsAt P x) (f₀ b)) := by
    rw [due,propext hc]
    refine congrArg (readPair _) (funext fun b => readMany_on _ _ _ _ _ fun f hf => ?_)
    rw [Stage.select,if_pos trivial]
    exact (hp _ hf).seq b
  rw [← heq]
  refine (h (groups_card P x) hr).trans
    ((mul_le_mul_of_nonneg_left (start_total hr hx hB ha (i := i) (hn := hn) (δ := Δ)
      (fun e he => (hp e he).price)) hL.le).trans_eq ?_)
  unfold densityBound weightAtPoints
  ring

end
end ConformalPhi4.Point
