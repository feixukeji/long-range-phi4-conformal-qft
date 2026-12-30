import ConformalPhi4.Point.InitialStage

/-! 点态上界与差分估计所需的各类起始根。 -/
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

namespace Paths
variable (V : Paths F K)
local notation "B₀" => unitPriceAt A C K n
local notation "M" => scalePrice P C ε K
include d V

theorem ordinary (l : ℕ) (hn : 2 ≤ n) (hx : x ∈ Conf (Fin n) R3)
    (hg : Spaced hn x z) (he : e ∈ groupsAt P x) :
    ∃ p, Launch A g m l x z e (atPrice hn Δ B₀ x e) False (fun _ => material A g m x e) p := by
  by_cases hl : 1 < e.card
  · have h := initial_packet d he
    have ha : 1 ≤ diameterCap n * 1 := by rw [mul_one]; exact diam_one n
    simpa only [mul_one] using
      (cluster_launch (hn := hn) (K := K) (z := z) (v := material A g m x e) d he l hx hl
        zero_le_one zero_lt_one ha (by rwa [mul_one]))
  obtain ⟨i,hi⟩ := (piece_subset (groups_parts ..) he).1
  have := one_piece hl hi
  subst e
  have hR := near_pos hn hx i
  obtain ⟨p,hp,hd,hs,hsite,hcost⟩ := V.start_fit d n l hR (y := tile x i) rfl (tile_mem x i)
    (hg.away P (i := i) (.inl rfl))
  refine ⟨p,hp,fun b => ⟨i,mem_singleton_self _,.inl (hsite b)⟩,?_,by simp [hd],?_⟩
  · rw [hcost,atPrice,weightAtPoints,prod_singleton]
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right (mul_pos (absorb_pos n) V.price_pos).le (jump_one P)).trans
        (fieldPrice_le A C K n)) (Real.rpow_pos_of_pos hR _).le
  intro b; rw [hs,material_single]

variable (hs : Shift hn x z i) (hu : 0 < ‖z i‖)

omit d in
lemma moved_price (hs : Shift hn x z i) (hu : 0 < ‖z i‖) :
    (absorbCap n * M * jumpFactor P) *
        (neighborDistance hn x i ^ (-Δ) * (‖z i‖/neighborDistance hn x i)^gainPower) ≤
      atPrice hn Δ B₀ x {i} * (‖z i‖/neighborDistance hn x i)^gainPower := by
  have hR := near_pos hn hs.conf i
  rw [atPrice,weightAtPoints,prod_singleton,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (fieldPrice_le A C K n)
    (by positivity)) (by positivity)

include hs hu in
theorem tiny (l : ℕ) (hl : ‖z i‖ < 1/4) (he : e ∈ groupsAt P x) (hi : i ∈ e) :
    ∃ p, Launch A g m l x z e
      (atPrice hn Δ B₀ x e * (‖z i‖/neighborDistance hn x i)^gainPower) False
      (fun _ => blendSeq (material A g m x e) (material A g m z e) (-1)) p := by
  by_cases hm : 1 < e.card
  · have ha := gain_lower hn hs.conf (cluster_near hn he hm hi) _ hu (by linarith)
    exact cluster_launch d he l hs.conf hm
      (Real.rpow_nonneg (div_nonneg hu.le (near_pos hn hs.conf i).le) _) hu ha
      (initial_diff d he hs hi hu hl)
  have := one_piece hm hi
  subst e
  have hR := near_pos hn hs.conf i
  have ht : tile x i = Δ₀ := tile_zero P (by rw [hs.center,norm_zero]; norm_num)
  have hz : tile z i = Δ₀ := by rw [← hs.small_tiles P hl,ht]
  have h₀ := hs.spaced.away P (i := i) (w := 0) (Or.inl hs.center.symm)
  obtain ⟨p,hp,hd,heq,hloc,hprice⟩ := V.close_fit (x := (z i).ofLp) d hR hu
    (near_cube (by change ‖z i‖ ≤ 1/2; linarith)) (by change ‖z i‖ ≤ 1; linarith) h₀ l n
  refine ⟨p,hp,fun b => ⟨i,mem_singleton_self _,Or.inl ((hloc b).trans ht.symm)⟩,
    hprice.le.trans (V.moved_price hs hu),by simp [hd],?_⟩
  intro b
  rw [heq,material_single,material_single,hz,ht,cubes,hs.center]
  rfl

include hs hu in
theorem large (l : ℕ) (hl : 1/4 ≤ ‖z i‖) :
    ∃ p, Launch A g m l x z {i}
      (atPrice hn Δ B₀ x {i} * (‖z i‖/neighborDistance hn x i)^gainPower) True
      (fun b => if b then material A g m x {i} else material A g m z {i}) p := by
  have hR := near_pos hn hs.conf i
  have ht : tile x i = Δ₀ := tile_zero P (by rw [hs.center,norm_zero]; norm_num)
  have h₀ := hs.spaced.away P (i := i) (w := 0) (Or.inl hs.center.symm)
  have h₁ := hs.spaced.away P (i := i) (w := z i) (Or.inr rfl)
  obtain ⟨p,hp,hd,he₁,he₂,hp₁,hp₂,hprice⟩ := V.jump_fit (x := (z i).ofLp) d hR hu
    (y := tile z i) rfl (tile_mem z i) hl h₀ h₁ l n
  refine ⟨p,hp,?_,hprice.le.trans (V.moved_price hs hu),by simp [hd],?_⟩
  · intro b
    cases b
    · exact ⟨i,mem_singleton_self _,.inr hp₂⟩
    exact ⟨i,mem_singleton_self _,.inl (hp₁.trans ht.symm)⟩
  intro b
  rw [material_single,material_single,ht,cubes,hs.center]
  cases b
  · exact he₂
  exact he₁

end Paths
end
end ConformalPhi4.Point
