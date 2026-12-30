import ConformalPhi4.Point.Continue

/-! 首次进入中心后切换至差分。移动距离不小于四分之一时，
预先给两条普通轨道留下足够的费用。 -/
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

lemma arrival (P : Plan N) (hu : 1/4 ≤ u) :
    ∃ k : ℕ, 2*u < (P.L:ℝ)^k ∧ (P.L:ℝ)^k ≤ 4*P.L*u := by
  have h : ∃ k : ℕ, 2*u < (P.L:ℝ)^k := pow_unbounded_of_one_lt _ P.L1
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  have ht := P.L1
  cases he : Nat.find h with
  | zero => rw [pow_zero]; nlinarith
  | succ k =>
    have hn := le_of_not_gt (Nat.find_min h (show k < Nat.find h by omega))
    rw [pow_succ]
    nlinarith

namespace Paths
variable (V : Paths F K) (r : ℕ) (hR : 0 < R)
  (hu : 0 < ‖euclid x‖) (hy : y.lev = 0) (hx : x ∈ cube y.pos)

omit [NeZero P.L] in
lemma full_speed (e : anchorAt P.L y k = Δ₀) (hk : (P.L:ℝ)^k ≤ 4*P.L*‖euclid x‖) :
    Fast F (V.moving r hR hu) k
      (difference (V.run Δ₀ 0 rfl Projection.origin_cube) (V.run y x hy hx) e) := by
  apply difference_fast
  intro i
  exact V.late r hR hu hk (apply_nonneg _ _)
    (V.fast _ _ _ _ _ _ _ _ k (Limit.anchor_origin P k) e i)

include d V hy hx hR hu in
theorem jump_fit (hl : 1/4 ≤ ‖euclid x‖)
    (h₀ : Away P R 0 0 sites) (h₁ : Away P R 0 x sites) (l : ℕ) (r : ℕ) :
    ∃ p : Stage A, Stage.Fit g m r 0 l 1 sites p ∧ p.diff = true ∧
      (p.raw true).seq = oneSeed A g m Δ₀ 0 ∧ (p.raw false).seq = oneSeed A g m y x ∧
      p.site true = Δ₀ ∧ p.site false = y ∧
      p.price = (absorbCap r * M * jumpFactor P) * (R^(-Δ) * (‖euclid x‖/R)^gainPower) := by
  obtain ⟨k,he,hk⟩ := arrival P hl
  have hctr := close_anchor P hy hx he
  let J := V.moving r hR hu
  let s := V.run Δ₀ 0 rfl Projection.origin_cube
  let z := V.run y x hy hx
  let ok := fun j (v : Bool → J.Layer A g m j) => Follows s (v true) ∧ Follows z (v false)
  let w : Bool → E3 := fun b => if b then 0 else x
  have hpos (j) (v) (h : ok j v) (b) : location P (w b) j ∈ cube (v b).clean.site.pos := by
    cases b
    · exact h.2.site
    exact h.1.site
  have hs (j) (hj : j ≤ k) := V.pre r hR hu
    ((pow_le_pow_right₀ P.L1.le hj).trans hk)
  have hstep (j) (v) (h : ok j v) (hj : j < k) :
      ∃ q, ok (j+1) q ∧ ∀ b, (v b).Leads (q b) := by
    obtain ⟨p₁,ht₁,he₁⟩ := follow_move d (s.exact_step j) h.1
      ((V.enough _ _ rfl Projection.origin_cube j).mono (hs _ hj))
    obtain ⟨p₂,ht₂,he₂⟩ := follow_move d (z.exact_step j) h.2
      ((V.enough y x hy hx j).mono (hs _ hj))
    exact ⟨fun b => if b then p₁ else p₂,⟨ht₁,ht₂⟩,fun b => by cases b; exact he₂; exact he₁⟩
  have hstop (v) (h : ok k v) : J.Joinable (w true) v :=
    join_diff d h.1 h.2 (V.full_speed r hR hu hy hx hctr hk)
  have hh : wickPrice P ε .linear ≤ J.expense 0 := (V.start_fee r hR).trans (hs 0 (Nat.zero_le _))
  obtain ⟨p₁,ht₁,he₁⟩ := first_leaf d s hh
  obtain ⟨p₂,ht₂,he₂⟩ := first_leaf d z hh
  let v := fun b : Bool => if b then p₁ else p₂
  have hv : ok 0 v := ⟨ht₁,ht₂⟩
  have ha (b) : Away P J.radius 0 (w b) sites := by cases b; exact h₁; exact h₀
  obtain ⟨p,⟨hd,hr,hp,_⟩,hf⟩ := J.pair_fit (ok := ok) (x := w)
    hpos hstep hstop hv (Nat.zero_le _) ha l
  refine ⟨p,hf,hd,?_,?_,?_,?_,hp.trans (V.move_amount r hR hu)⟩
  · rw [hr]; exact he₁
  · rw [hr]; exact he₂
  · rw [Stage.site,hr]; exact p₁.place.symm.trans ht₁.1
  rw [Stage.site,hr]; exact p₂.place.symm.trans ht₂.1

end Paths
end
end ConformalPhi4.Point
