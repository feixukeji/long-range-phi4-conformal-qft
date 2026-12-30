import ConformalPhi4.WardTwo
import ConformalPhi4.WardLayerRatio

/-! §9.6 末端取值。用 2^|X| 作支配函数，体积可以沿任意同层穷竭趋于无穷。 -/

open Finset Filter Topology
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Step Ins Extraction Classical
noncomputable section
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

def Orbit.endValue (O : Orbit P e) (Λ : Finset Blk) (k : Finset Blk → ℝ) : ℝ :=
  insertOne (Tch P.L) Λ (fun x => Real.exp (-O.bulk.V x 0)) (fun X => O.bulk.K X 0) k /
    O.layerOut Λ ∅

theorem Orbit.endValue_eq (O : Orbit P e) (Λ : Finset Blk) (k : Finset Blk → ℝ) :
    O.endValue Λ k = ∑ X ∈ Λ.powerset, k X * O.layerRatio Λ X := by
  rw [endValue,insertOne,Finset.sum_div]
  exact sum_congr rfl fun X _ => by rw [layerRatio,mul_div_assoc]; rfl

theorem Plan.layer_end (P : Plan N) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (O : Orbit P e) (i : ℕ) (k : Finset Blk → ℝ),
      (∀ X, k X ≠ 0 → ∀ x ∈ X, x.lev = i) →
      Summable (fun X => 2^X.card * |k X|) →
      let b := ∑' X, 2^X.card * |k X|
      let v := ∑' X, k X * O.infiniteRatio i X
      Summable (fun X => k X * O.infiniteRatio i X) ∧ |v| ≤ b ∧
      (∀ Λ, (∀ x ∈ Λ, x.lev = i) → |O.endValue Λ k| ≤ b) ∧
      ∀ V : ℕ → Finset Blk, (∀ n, ∀ x ∈ V n, x.lev = i) →
        (∀ x : Blk, x.lev = i → ∀ᶠ n in atTop, x ∈ V n) →
        Tendsto (fun n => O.endValue (V n) k) atTop (𝓝 v) := by
  obtain ⟨C,_,ha⟩ := P.layer_bounds
  filter_upwards [ha] with e hb
  intro O i k hk hi b v
  have h₁ (X) : ‖k X * O.infiniteRatio i X‖ ≤ 2^X.card * |k X| := by
    by_cases hz : k X = 0
    · simp [hz]
    obtain ⟨hp,hu,_⟩ := (hb O i X (hk X hz)).2.1
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have h₂ (Λ : Finset Blk) (hΛ : ∀ x ∈ Λ, x.lev = i) (X : Finset Blk) (hx : X ⊆ Λ) :
      |k X * O.layerRatio Λ X| ≤ 2^X.card * |k X| := by
    obtain ⟨hp,hu,_⟩ := (hb O i X (fun x hx' => hΛ x (hx hx'))).1 Λ hΛ hx
    rw [abs_mul,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hs := hi.of_norm_bounded h₁
  refine ⟨hs,?_,?_,?_⟩
  · exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum h₁ hi)
  · intro Λ hΛ
    rw [O.endValue_eq]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun X hx => h₂ Λ hΛ X (mem_powerset.mp hx))).trans
      (hi.sum_le_tsum _ fun _ _ => by positivity))
  · intro V hV hex
    let u (n : ℕ) (X : Finset Blk) := if X ⊆ V n then k X * O.layerRatio (V n) X else 0
    have hlim : Tendsto (fun n => ∑' X, u n X) atTop (𝓝 v) := by
      refine tendsto_tsum_of_dominated_convergence hi (fun X => ?_) (Eventually.of_forall fun n X => ?_)
      · by_cases h0 : k X = 0
        · simp [u,h0]
        have hl := (hb O i X (hk X h0)).2.2 V hV hex
        have hev : ∀ᶠ n in atTop, X ⊆ V n :=
          (eventually_all_finset X).mpr fun x hx => hex x (hk X h0 x hx)
        exact (hl.const_mul (k X)).congr' (hev.mono fun n hn => (if_pos hn).symm)
      · rw [Real.norm_eq_abs]
        unfold u
        split
        · exact h₂ _ (hV n) _ (by assumption)
        · rw [abs_zero]; positivity
    refine hlim.congr fun n => ?_
    rw [O.endValue_eq,tsum_eq_sum (s := (V n).powerset)]
    · exact sum_congr rfl fun X hx => if_pos (mem_powerset.mp hx)
    · exact fun X hx => if_neg (fun h => hx (mem_powerset.mpr h))

end
end ConformalPhi4.BMS
