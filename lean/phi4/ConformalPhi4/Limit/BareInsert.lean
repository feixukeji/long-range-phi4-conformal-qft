import ConformalPhi4.Limit.TraceMono

/-! 以完整的裸势吸收一到九次迹多项式。单个连通集上的活动度
给出 InsertionFormula 可以直接使用的锚定输入。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {j : ℕ}
local notation "V" => BMS.Field A.S.rg.σ A.S.rg.hσ X

def monoCost (A : D.Dynamics P ε) (X : Finset Blk) (j : ℕ) :=
  (1+A.S.rg.h)^j * (1+pointCost A j) * 2^X.card

lemma power_absorb (A : D.Dynamics P ε) (hx : IsPoly P.L 0 X) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) (hj : j ≤ 9) :
    (directionNorm A.S.rg.σ A.S.rg.hσ X φ + A.S.rg.h)^j *
      (2^X.card * Real.exp (-(D.center P.L ε/4) * quarticOn (blockRegion X) φ)) ≤
        monoCost A X j * largeReg P.κ φ := by
  let u := directionNorm A.S.rg.σ A.S.rg.hσ X φ
  let Q := quarticOn (blockRegion X) φ
  let E := Real.exp (1/8 * D.center P.L ε * Q)
  let G := largeReg P.κ φ
  have h₀ : 0 ≤ u := apply_nonneg _ _
  have h₁ : 0 ≤ Q := sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have h₂ : 0 < D.center P.L ε := A.S.pos
  have h₃ : 1 ≤ G := Real.one_le_exp (mul_nonneg P.κp.le
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity))
  have h₄ : 1 ≤ E := Real.one_le_exp (by positivity)
  have h₅ := h_positive A
  have h₆ : 0 ≤ pointCost A j := abs_nonneg _
  have hg := zero_le_one.trans h₃
  have hq : max 1 u ^ j ≤ (1 + pointCost A j) * E * G := by
    rw [add_mul,one_mul,add_mul]
    rcases le_total 1 u with hu|hu
    · rw [max_eq_right hu]
      exact (trace_power A hx φ j hj).trans
        (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans h₄) hg))
    rw [max_eq_left hu,one_pow]
    exact (one_le_mul_of_one_le_of_one_le h₄ h₃).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg h₆ (zero_le_one.trans h₄)) hg))
  have h : u + A.S.rg.h ≤ (1+A.S.rg.h)*max 1 u := by
    rw [add_mul,one_mul]
    exact add_le_add (le_max_right ..) (le_mul_of_one_le_right h₅.le (le_max_left ..))
  let H := Real.exp (-(D.center P.L ε/4) * Q)
  have he : E * H ≤ 1 := by
    rw [show E * H = _ from (Real.exp_add _ _).symm,Real.exp_le_one_iff]
    linarith [mul_nonneg h₂.le h₁]
  have hm : (u + A.S.rg.h)^j ≤ (1+A.S.rg.h)^j * ((1 + pointCost A j)*E*G) := by
    refine (pow_le_pow_left₀ (by positivity) h j).trans ?_
    rw [mul_pow]; gcongr
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (2:ℝ)^X.card * Real.exp
    (-(D.center P.L ε/4)*Q))).trans ?_
  exact (show _ = monoCost A X j * G * (E * H) from by unfold monoCost H; ring).le.trans
    (mul_le_of_le_one_right (by unfold monoCost; positivity) he)

theorem monomial_cost (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hx : IsPoly P.L 0 X)
    {F : V → ℂ} (hf : Regular F) (hj : j ≤ 9)
    (hF : ∀ φ, fieldJet A.S.rg.h F φ ≤
      ENNReal.ofReal ((directionNorm A.S.rg.σ A.S.rg.hσ X φ + A.S.rg.h)^j)) :
    let w := fun φ => F φ * Complex.exp (-potentialAt A g μ 0 X φ)
    Regular w ∧ fieldNorm A.S.rg.h P.κ w ≤ ENNReal.ofReal (monoCost A X j) := by
  have hr : Regular (fun φ => Complex.exp (-potentialAt A g μ 0 X φ)) :=
    ((A.trace_bound hx.2).potential_regular MeasurableSet.univ _ _ _).neg.exp
  refine ⟨hf.mul hr,fieldNorm_le_of_jet fun φ => ?_⟩
  have h := (A.local_est.stability X 0 hx.2 (blockRegion X) (region_meas _) (Set.Subset.refl _)
    _ _ (hc.couplings he 0)).1
  rw [potential_full] at h
  refine (fieldJet_mul_le hf hr (h_positive A).le φ).trans
    ((mul_le_mul (hF _) (stableJet h _) zero_le zero_le).trans ?_)
  rw [← ENNReal.ofReal_mul (pow_nonneg (add_nonneg (apply_nonneg _ _) (h_positive A).le) _),
    ← ENNReal.ofReal_mul' (show 0 ≤ largeReg P.κ φ from (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (power_absorb A hx φ hj)

lemma single_cost (A : D.Dynamics P ε) {κ : ℝ} {w : Data A}
    (h : ∀ Y, Y ≠ X → ∀ φ, w Y φ = 0) :
    large A 0 0 κ w ≤ polymerWeight P.L 0 X * fieldNorm A.S.rg.h κ (w X) := by
  unfold large globalFieldNorm polymerNorm
  refine iSup_le fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  by_cases hx : ∃ Y ∈ S, Y.val = X
  · obtain ⟨Y,hY,e⟩ := hx
    rw [sum_eq_single_of_mem Y hY]
    · subst X; exact le_rfl
    intro Z _ hn
    have he : w Z.val = fun _ => 0 := funext (h _ (fun ez => hn (Subtype.ext (ez.trans e.symm))))
    simp [he,fieldNorm]
  rw [sum_eq_zero (fun Y hy => ?_)]
  · exact zero_le
  have he : w Y.val = fun _ => 0 := funext (h _ fun e => hx ⟨Y,hy,e⟩)
  simp [he,fieldNorm]

theorem mark_of_monomial (hc : A.Critical g μ) (he : P.A*ε ≤ 1)
    (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hx : IsPoly P.L 0 X)
    {F : V → ℂ} (hf : Regular F) (hj : j ≤ 9)
    (hF : ∀ φ, fieldJet A.S.rg.h F φ ≤
      ENNReal.ofReal ((directionNorm A.S.rg.σ A.S.rg.hσ X φ + A.S.rg.h)^j)) :
    ∃ k : Family A, (∀ x ∈ X, Volume.Input A P.κ {x} k) ∧
      (∀ Y, Y ≠ X → ∀ φ, values k Y φ = 0) ∧
      large A 0 0 P.κ (values k) ≤ polymerWeight P.L 0 X * ENNReal.ofReal (monoCost A X j) ∧
      ∀ φ : Sm, observable A g μ X (values k) φ = F (restrictSmooth A.S.rg.σ A.S.rg.hσ X φ) := by
  obtain ⟨⟨W,hW⟩,hB⟩ := monomial_cost hc he hx hf hj hF
  let k : Family A := fun Y => if hy : X = Y then hy ▸ W else Activity.const 0
  have h0 (Y) (hy : Y ≠ X) : ∀ φ, values k Y φ = 0 := by
    intro φ; simp only [k,values,dif_neg (Ne.symm hy)]; rfl
  have h1 : values k X = W.toFun := by simp [values,k]
  have hh := single_cost A (κ := P.κ) h0
  rw [h1,hW] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hB zero_le)
  have hn := ne_top_of_le_ne_top (by unfold polymerWeight; finiteness) hh'
  refine ⟨k,fun x h => ?_,h0,hh',fun φ => ?_⟩
  · refine ⟨⟨Step.conn_singleton _ _,fun y hy => (mem_singleton.mp hy).symm ▸ hx.2 x h⟩,
      ⟨fun Y hy => h0 Y (fun e => hy (e.symm ▸ hx)),fun Y hy => h0 Y (fun e => hy
        (singleton_subset_iff.mpr (e.symm ▸ h))),fun Y => ⟨k Y,rfl⟩⟩,hn,
      ne_top_of_le_ne_top hn (star_le_large A hs _ _)⟩
  rw [observable,sum_eq_single_of_mem X (mem_powerset.mpr (Subset.refl X))]
  · dsimp only
    rw [h1,hW]
    dsimp only
    rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
  intro Y _ hy
  dsimp only
  rw [h0 Y hy,zero_mul]

end
end ConformalPhi4.Limit
