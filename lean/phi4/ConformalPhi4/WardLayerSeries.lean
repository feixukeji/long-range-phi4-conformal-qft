import Mathlib.Analysis.Normed.Group.Tannery
import ConformalPhi4.WardLayerHyp

/-! 同层体气体的挖洞对数比。只要区域穷竭固定层，极限与形状无关。 -/

open Finset Filter Topology
namespace ConformalPhi4.BMS.Orbit
open Flow Flow.FC Tiling Step GasLog Cluster Polymer Classical
noncomputable section

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  (O : Orbit P e) {i : ℕ} {Λ X : Finset Blk}

/-- log Ξ 中与 X 接触并在第 i 层的项。 -/
def holeTerm (i : ℕ) (X Y : Finset Blk) :=
  if IsPoly P.L i Y ∧ ¬ Apart (Tch P.L) X Y then jj (Tch P.L) O.gasActivity Y else 0

private lemma bridges_eq (hΛ : ∀ x ∈ Λ, x.lev = i) (X : Finset Blk) :
    bridges (Tch P.L) Λ (nbr (Tch P.L) Λ X) (nbr (Tch P.L) Λ X) =
      Λ.powerset.filter (fun Y => IsPoly P.L i Y ∧ ¬ Apart (Tch P.L) X Y) := by
  ext Y
  simp only [bridges,mem_filter,mem_powerset,and_self]
  unfold IsPoly
  by_cases hy : Y ⊆ Λ
  swap
  · simp [hy]
  have hlev : ∀ x ∈ Y, x.lev = i := fun x hx => hΛ x (hy hx)
  have hiff : ¬Disjoint (nbr (Tch P.L) Λ X) Y ↔ ¬ Apart (Tch P.L) X Y := by
    rw [not_disjoint_iff]
    unfold Apart
    push Not
    constructor
    · rintro ⟨y,hn,hy⟩
      obtain ⟨_,x,hx,ht⟩ := mem_filter.mp hn
      exact ⟨x,hx,y,hy,ht⟩
    · rintro ⟨x,hx,y,hy',ht⟩
      exact ⟨y,mem_filter.mpr ⟨hy hy',x,hx,ht⟩,hy'⟩
  simp [hy,hiff]
  exact fun _ _ => hlev

theorem holeTerm_sum (he : P.A*e ≤ 1) (hv : P.coeff*e ≤ Real.log 2)
    (hsmall : P.zeroCoeff*e^2 ≤ 1/4) (hΛ : ∀ x ∈ Λ, x.lev = i) (X : Finset Blk) :
    ∑ Y ∈ Λ.powerset, O.holeTerm i X Y =
      holeLog (Tch P.L) Λ O.gasActivity (nbr (Tch P.L) Λ X) := by
  have hH := O.layer_hyp he hv hsmall hΛ
  have hp : ∀ A ⊆ Λ, 0 < Xi (Tch P.L) O.gasActivity A := fun A ha =>
    Xi_pos (a := fun Y _ => O.gasActivity Y) hH A ha
  have h := crossLog_connected hH.refl hH.symm O.gas_zero hp
    (nbr (Tch P.L) Λ X) (nbr (Tch P.L) Λ X)
  rw [bridges_eq hΛ,crossLog,union_idempotent,add_sub_cancel_right,sum_filter] at h
  exact h.symm

lemma layer_number : (27:ℝ) * (16/4096 * Real.exp 1) ≤ 1 := by
  have h₁ := Real.add_one_le_exp (-(1/2) : ℝ)
  have h₂ : Real.exp (-(1/2)) * Real.exp (1/2) = 1 := by rw [← Real.exp_add]; simp
  have h₃ : Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) := by rw [← Real.exp_add]; norm_num
  have h₄ : Real.exp (1/2) ≤ 2 := by nlinarith [Real.exp_pos (1/2:ℝ)]
  rw [h₃]; nlinarith [Real.exp_pos (1/2:ℝ)]

theorem holeTerm_abs (he : P.A*e ≤ 1) (hv : P.coeff*e ≤ Real.log 2)
    (hsmall : P.zeroCoeff*e^2 ≤ 1/4) (hΛ : ∀ x ∈ Λ, x.lev = i) (hx : X ⊆ Λ) :
    ∑ Y ∈ Λ.powerset, |O.holeTerm i X Y| ≤ X.card * (6 * (P.zeroCoeff*e^2)) := by
  let A := nbr (Tch P.L) Λ X
  have hp := P.zeroCoeff_pos
  have hθ : 0 ≤ P.zeroCoeff*e^2 := by positivity
  have hH := O.layer_hyp he hv hsmall hΛ
  have hd : ((27:ℕ):ℝ) * (16/4096 * Real.exp 1) ≤ 1 := by exact_mod_cast layer_number
  have h := bridge_sum (a := fun Y _ => O.gasActivity Y) hH hθ hd A A
    (d := 0) (fun _ _ => Nat.zero_le _)
  rw [pow_zero,one_mul] at h
  have heq : ∑ Y ∈ Λ.powerset, |O.holeTerm i X Y| =
      ∑ Y ∈ bridges (Tch P.L) Λ A A, |jj (Tch P.L) O.gasActivity Y| := by
    unfold A
    rw [bridges_eq hΛ,sum_filter]
    exact sum_congr rfl fun Y _ => by unfold holeTerm; split <;> simp
  rw [heq]
  refine le_trans (b := ∑ Y ∈ bridges (Tch P.L) Λ A A,
    6 * (P.zeroCoeff*e^2) * Y.card * (2/(4096:ℝ))^Y.card) (sum_le_sum fun Y hy => ?_) (h.trans ?_)
  · have hs := mem_powerset.mp (mem_filter.mp (mem_filter.mp hy).1).1
    have h' := (Jet.norm_le_J _ _).trans (jj_bound (a := fun Y _ => O.gasActivity Y) hH hs).2
    simpa only [Complex.norm_real,Real.norm_eq_abs] using h'
  · have hc : (A.card:ℝ) ≤ 27 * X.card := by exact_mod_cast card_nbr hH.deg hx
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right layer_number
      (show 0 ≤ X.card * (6 * (P.zeroCoeff*e^2)) by positivity)]

theorem holeTerm_summable (he : P.A*e ≤ 1) (hv : P.coeff*e ≤ Real.log 2)
    (hsmall : P.zeroCoeff*e^2 ≤ 1/4) (hx : ∀ x ∈ X, x.lev = i) :
    Summable (O.holeTerm i X) ∧
      ∑' Y, |O.holeTerm i X Y| ≤ X.card * (6 * (P.zeroCoeff*e^2)) := by
  have h (s : Finset (Finset Blk)) : ∑ Y ∈ s, |O.holeTerm i X Y| ≤ X.card * (6 * (P.zeroCoeff*e^2)) := by
    let A := X ∪ (s.biUnion id).filter fun x => x.lev = i
    have hA : ∀ x ∈ A, x.lev = i := fun x h => (mem_union.mp h).elim (hx x)
      (fun h' => (mem_filter.mp h').2)
    refine le_trans ?_ (O.holeTerm_abs he hv hsmall hA (show X ⊆ A from subset_union_left))
    rw [← sum_filter_of_ne (p := IsPoly P.L i) (by
      intro Y _ hn; by_contra hy; exact hn (by simp [holeTerm,hy]))]
    refine sum_le_sum_of_subset_of_nonneg (fun Y hy => mem_powerset.mpr ?_) (fun _ _ _ => abs_nonneg _)
    obtain ⟨hy,hp⟩ := mem_filter.mp hy
    exact fun x hx => mem_union_right _ (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨Y,hy,hx⟩,hp.2 x hx⟩)
  exact ⟨summable_abs_iff.mp (summable_of_sum_le (fun _ => abs_nonneg _) h),
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) h⟩

/-- 所有穷竭序列收敛到同一和。 -/
theorem holeLog_limit (he : P.A*e ≤ 1) (hv : P.coeff*e ≤ Real.log 2)
    (hsmall : P.zeroCoeff*e^2 ≤ 1/4) (hx : ∀ x ∈ X, x.lev = i)
    {α : Type*} {l : Filter α} (V : α → Finset Blk)
    (hV : ∀ n, ∀ x ∈ V n, x.lev = i) (hex : ∀ x : Blk, x.lev = i → ∀ᶠ n in l, x ∈ V n) :
    Tendsto (fun n => holeLog (Tch P.L) (V n) O.gasActivity (nbr (Tch P.L) (V n) X))
      l (𝓝 (∑' Y, O.holeTerm i X Y)) := by
  let W := fun n Y => if Y ⊆ V n then O.holeTerm i X Y else 0
  have hm := (O.holeTerm_summable he hv hsmall hx).1.abs
  have ht : Tendsto (fun n => ∑' Y, W n Y) l (𝓝 (∑' Y, O.holeTerm i X Y)) := by
    refine tendsto_tsum_of_dominated_convergence hm (fun Y => ?_) (Eventually.of_forall fun n Y => ?_)
    · by_cases hy : IsPoly P.L i Y
      · have hs : ∀ᶠ n in l, Y ⊆ V n :=
          (eventually_all_finset Y).mpr fun x hx => hex x (hy.2 x hx)
        exact tendsto_const_nhds.congr' (hs.mono fun n h => (if_pos h).symm)
      · simp [W,holeTerm,hy]; exact tendsto_const_nhds
    · unfold W; split <;> simp
  refine ht.congr fun n => ?_
  rw [← O.holeTerm_sum he hv hsmall (hV n),tsum_eq_sum (s := (V n).powerset)]
  · exact sum_congr rfl fun Y hy => if_pos (mem_powerset.mp hy)
  · exact fun Y hy => if_neg (fun h => hy (mem_powerset.mpr h))

end
end ConformalPhi4.BMS.Orbit
