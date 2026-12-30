import ConformalPhi4.WardCenterNorm

/-! Potential replacement on the normalized layer. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Wick
variable (H : A.Critical g m) (hr : A.WickReady)
  (j : Power) {z : E3} (hy : y.lev = 0) (hz : z ∈ cube y.pos)

def preG (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) :=
  (((P.L:ℝ)^ε : ℝ) : ℂ) * (A.input g m k).g

def preM (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) :=
  (((P.L:ℝ)^((3+ε)/2) : ℝ) : ℂ) * (A.input g m k).m

def preData (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (y : Blk) (z : E3) (j : Power) :
    RemainderData A.S.rg.σ A.S.rg.hσ :=
  atom y z j (A.preG g m k) (A.preM g m k) ((A.J.D.C : E3 → ℝ) 0)

def preWeight (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (y : Blk)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ {y}) :=
  weight (A.preG g m k) (A.preM g m k) ((A.J.D.C : E3 → ℝ) 0) φ

include H hr hy in
theorem Critical.pre_stable (k : ℕ) :
    StablePotential (X := {y}) (hσ := A.S.rg.hσ) A.S.rg.h A.S.rg.t (D.center P.L ε)
      (blockRegion {y}) (potential Set.univ (A.preG g m k) (A.preM g m k) ((A.J.D.C : E3 → ℝ) 0)) := by
  have hs := (A.local_est.stability {y} 0 (by simpa using hy) (blockRegion {y}) (region_meas _)
    (Set.Subset.refl _) _ _ (H.couplings hr.2.2 k)).2.2
  rw [potential_full,A.next] at hs
  exact hs

include H hr hy hz in
theorem Critical.pre_input (k : ℕ) :
    ∃ v : A.V y, v.val = A.preData g m k y z j ∧ ε * Anchored.size v ≤ vectorH P j ∧
      Anchored.starNorm v ≤ vectorT P :=
  stable_atom j hy hz A _ _ (H.pre_stable hr hy k)

include H in
lemma Critical.next_eq (k : ℕ) :
    Weights.next A.J.M (A.input g m k) = ((A.input g m (k+1)).g,(A.input g m (k+1)).m) := by
  rw [show A.input g m (k+1) = _ from H.step k]
  exact next_couplings A.J.M P.odd (A.input g m k) A.J.v

def changePrice (P : Plan N) := 32 * Weights.factor P.CL P.cL * P.A^2

theorem changePrice_pos (P : Plan N) : 0 < changePrice P := by
  have ha := P.Ap
  have h := (Weights.factor_bounds P.CL P.clp).1
  unfold changePrice; positivity

include H hr hy in
theorem Critical.gap_star (k : ℕ) :
    zeroFieldNorm A.S.rg.t (fun φ => A.physicalWeight g m (k+1) y φ - A.preWeight g m k y φ)
      ≤ ENNReal.ofReal (changePrice P * ε^2) := by
  let X : Finset Blk := {y}
  have hx : ∀ l ∈ X, l.lev = 0 := by simpa [X] using hy
  let Y := X.image (blockAtLayer 1)
  let V := Weights.gap (X := Y) A.J.M (A.input g m k)
  have hs := (P.est ε ⟨A.S.small.range.1,A.S.small.bms⟩ _ A.S.range A.J.D A.J.M).2.1
  have he := Weights.estimates A.local_est hs P.κp.le A.alpha_nonneg
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (H.adm k) (l := blockAtLayer 1 y) rfl
    P.clp A.S.pos (A.S.range.2.trans hr.2.2) hr.2.1
  have hY : ∀ l ∈ Y, l.lev = 1 := by simp [Y,blockAtLayer]
  have ht := A.trace_bound hY
  have hv : Regular V := ((ht.potential_regular MeasurableSet.univ _ _ _).neg.exp).sub
    (ht.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hve : (fun φ => A.physicalWeight g m (k+1) y φ - A.preWeight g m k y φ) =
      V ∘ layerFieldEquiv hx 1 := by
    funext φ
    simp only [V,Weights.gap,Weights.nextV,Projection.coarse,Function.comp_apply,layer_potential,
      H.next_eq k,A.next]
    rfl
  rw [hve,layerFieldEquiv_zeroFieldNorm hx 1 _ (hv.fixed.smooth 0)]
  have hb : zeroFieldNorm A.S.rg.t V ≤ ENNReal.ofReal
      (32 * (Weights.factor P.CL P.cL * (D.center P.L ε)^2)) := by
    unfold V Y X
    rw [image_singleton]
    exact he.2
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold changePrice
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.S.pos.le A.S.range.2 2)
    (Weights.factor_bounds P.CL P.clp).1.le
  linarith only [h]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
