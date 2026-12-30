import ConformalPhi4.WardLayerRatio
import ConformalPhi4.WardDistance

/-! 同层气体的截断关联。分离距离 d 来自两个闭块集之间的最大范数距离。 -/
open Finset Filter Topology
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Step GasLog Cluster Polymer ConformalPhi4.Lattice Classical
noncomputable section

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {L i : ℕ} {Λ X Y : Finset Blk} {d : ℕ}

theorem bridge_length (hl : 0 < L) (hΛ : ∀ x ∈ Λ, x.lev = i)
    (hx : X ⊆ Λ) (hy : Y ⊆ Λ) (hgap : BlockGap X Y (d+1:ℝ))
    (Z : Finset Blk) (hz : Z ∈ bridges (Tch L) Λ (nbr (Tch L) Λ X) (nbr (Tch L) Λ Y)) :
    d ≤ 2*Z.card := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hz
  obtain ⟨hs,hc⟩ := mem_filter.mp h₁
  have hp : IsPoly L i Z := ⟨hc,fun z h => hΛ z (mem_powerset.mp hs h)⟩
  obtain ⟨a,ha,haz⟩ := not_disjoint_iff.mp h₂
  obtain ⟨b,hb,hbz⟩ := not_disjoint_iff.mp h₃
  obtain ⟨ha',x,hx',ht⟩ := mem_filter.mp ha
  obtain ⟨hb',y,hy',hu⟩ := mem_filter.mp hb
  obtain ⟨k,hk⟩ := hgap x hx' y hy'
  have adj {x a : Blk} (h : Tch L x a) (hx : x ∈ Λ) (ha : a ∈ Λ) :
      |(x.pos k : ℝ) - a.pos k| ≤ 1 := by
    rw [show x = ⟨i,x.pos⟩ from Blk.ext (hΛ x hx) rfl,
      show a = ⟨i,a.pos⟩ from Blk.ext (hΛ a ha) rfl] at h
    exact_mod_cast (tch_same hl i _ _).mp h k
  have h₄ := adj ht (hx hx') ha'
  have h₅ := adj hu (hy hy') hb'
  rw [abs_sub_comm] at h₅
  have h₆ := polymer_diameter hl hp haz hbz k
  have h₇ := abs_sub_le (x.pos k : ℝ) (a.pos k) (y.pos k)
  have h₈ := abs_sub_le (a.pos k : ℝ) (b.pos k) (y.pos k)
  exact_mod_cast (by linarith only [hk,h₄,h₅,h₆,h₇,h₈] : (d:ℝ) ≤ 2*Z.card)

namespace Orbit
variable (O : Orbit P e)

theorem layer_cross_log (he : P.A*e ≤ 1) (hv : P.coeff*e ≤ Real.log 2)
    (hsmall : P.zeroCoeff*e^2 ≤ 1/4) (hΛ : ∀ x ∈ Λ, x.lev = i)
    (hx : X ⊆ Λ) (hy : Y ⊆ Λ) (hd : Disjoint X Y) (hgap : BlockGap X Y (d+1:ℝ)) :
    |Real.log (O.layerRatio Λ (X ∪ Y)) - Real.log (O.layerRatio Λ X) -
      Real.log (O.layerRatio Λ Y)| ≤ X.card * (6 * (P.zeroCoeff*e^2)) / 2^d := by
  let A := nbr (Tch P.L) Λ X
  let B := nbr (Tch P.L) Λ Y
  have hH := O.layer_hyp he hv hsmall hΛ
  have hθ := mul_nonneg P.zeroCoeff_pos.le (sq_nonneg e)
  have hnum := layer_number
  have hjet := (crossLog_decay (a := fun Y _ => O.gasActivity Y) hH
    (fun Z hn _ => O.gas_zero Z hn) hθ (by exact_mod_cast hnum)
    A B (bridge_length P.odd.pos hΛ hx hy hgap)).2
  have hb := (Jet.norm_le_J _ _).trans hjet
  simp only [Complex.norm_real,Real.norm_eq_abs] at hb
  have heq : Real.log (O.layerRatio Λ (X ∪ Y)) - Real.log (O.layerRatio Λ X) -
      Real.log (O.layerRatio Λ Y) = crossLog (Tch P.L) Λ O.gasActivity A B := by
    rw [(O.layer_log he hv hsmall hΛ (union_subset hx hy)).2,(O.layer_log he hv hsmall hΛ hx).2,
      (O.layer_log he hv hsmall hΛ hy).2,sum_union hd,Bulk.nbr_union,crossLog]
    unfold A B; ring
  rw [heq]
  refine hb.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hc : (A.card:ℝ) ≤ 27 * X.card := by exact_mod_cast card_nbr hH.deg hx
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hnum
    (show 0 ≤ X.card * (6 * (P.zeroCoeff*e^2)) by positivity)]

theorem layer_log_bound (he : P.A*e ≤ 1) (hv : P.coeff*e ≤ Real.log 2)
    (hsmall : P.zeroCoeff*e^2 ≤ 1/4) (hΛ : ∀ x ∈ Λ, x.lev = i) (hx : X ⊆ Λ) :
    Real.log (O.layerRatio Λ X) ≤ X.card * (P.coeff * e + 6 * (P.zeroCoeff*e^2)) := by
  rw [(O.layer_log he hv hsmall hΛ hx).2,← O.holeTerm_sum he hv hsmall hΛ,mul_add]
  refine (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add ?_ ?_))
  · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => O.V_zero x)).trans_eq
      (by rw [sum_const,nsmul_eq_mul]))
  · exact (abs_sum_le_sum_abs _ _).trans (O.holeTerm_abs he hv hsmall hΛ hx)

theorem layer_connected (he : P.A*e ≤ 1) (hv : P.coeff*e ≤ Real.log 2)
    (hsmall : P.zeroCoeff*e^2 ≤ 1/4) (hs : P.coeff * e + 6 * (P.zeroCoeff*e^2) ≤ Real.log 2/2)
    (hΛ : ∀ x ∈ Λ, x.lev = i) (hx : X ⊆ Λ) (hy : Y ⊆ Λ) (hd : Disjoint X Y)
    (hgap : BlockGap X Y (d+1:ℝ)) :
    |O.layerRatio Λ (X ∪ Y) - O.layerRatio Λ X * O.layerRatio Λ Y| ≤
      2^(X.card+Y.card) * (2 / Real.log 2) * (6 * (P.zeroCoeff*e^2) / 2^d) := by
  have hp (A) (ha : A ⊆ Λ) := (O.layer_log he hv hsmall hΛ ha).1
  have hl (A) (ha : A ⊆ Λ) := (O.layer_log_bound he hv hsmall hΛ ha).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  have hC := P.zeroCoeff_pos
  refine exp_close (hp _ (union_subset hx hy)) (mul_pos (hp _ hx) (hp _ hy))
    ?_ ?_ ?_ (by positivity)
  · rw [← card_union_of_disjoint hd]
    exact hl _ (union_subset hx hy)
  · rw [Real.log_mul (hp _ hx).ne' (hp _ hy).ne',Nat.cast_add,add_mul]
    exact add_le_add (hl _ hx) (hl _ hy)
  · rw [Real.log_mul (hp _ hx).ne' (hp _ hy).ne',← sub_sub,← mul_div_assoc]
    exact (O.layer_cross_log he hv hsmall hΛ hx hy hd hgap).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by simp) (by positivity))
        (by positivity))

end Orbit
end
end ConformalPhi4.BMS
