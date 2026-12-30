import ConformalPhi4.Point.AmplitudeResult

/-! 任意固定阶的多项式插入。B2(ii) 只用一次项，
代入 φ/(n+1) 后取 n 次方，仍留有完整的九阶喷射控制。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {j : ℕ}
local notation "V" => BMS.Field A.S.rg.σ A.S.rg.hσ X

lemma gradient_scale {σ : ℕ} {hσ : 2 ≤ σ} (φ : BMS.Field σ hσ X) (r : ℝ) :
    gradientEnergy (r • φ) = r^2 * gradientEnergy φ := by
  rw [gradientEnergy,gradientEnergy,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split
  · rw [mul_zero]
  change ‖r • (φ.val.ofLp x).ofLp a‖ ^ 2 = r ^ 2 * ‖(φ.val.ofLp x).ofLp a‖ ^ 2
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

def highCost (A : D.Dynamics P ε) (j : ℕ) := (((j:ℝ)+1) * pointCost A 1)^j

lemma highCost_nn (A : D.Dynamics P ε) (j : ℕ) : 0 ≤ highCost A j :=
  pow_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) _

private lemma scale_power (j : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let r := ((j:ℝ)+1)⁻¹
    (Real.exp (u * r^4) * Real.exp (v * r^2))^j ≤ Real.exp u * Real.exp v := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  have h₁ : r ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have h₂ : (j:ℝ)*r ≤ 1 := by
    unfold r
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hk (k : ℕ) (h : k ≠ 0) : (j:ℝ) * r^k ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one hr.le h₁ h) (Nat.cast_nonneg _)).trans h₂
  rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,mul_add,
    mul_left_comm _ u,mul_left_comm _ v]
  exact add_le_add (mul_le_of_le_one_right hu (hk 4 (by decide)))
    (mul_le_of_le_one_right hv (hk 2 (by decide)))

lemma trace_all (A : D.Dynamics P ε) (hx : IsPoly P.L 0 X)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) (j : ℕ) :
    directionNorm A.S.rg.σ A.S.rg.hσ X φ ^ j ≤
      highCost A j * Real.exp (1/8 * D.center P.L ε * quarticOn (blockRegion X) φ) *
        largeReg P.κ φ := by
  let r := ((j:ℝ)+1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have ht := trace_power A hx (r • φ) 1 (by decide)
  rw [pow_one,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos hr,quarticOn_smul,
    largeReg,gradient_scale,show r = ((j:ℝ)+1)⁻¹ from rfl,inv_mul_le_iff₀ (by positivity)] at ht
  let u := 1/8 * D.center P.L ε * quarticOn (blockRegion X) φ
  let v := P.κ * gradientEnergy φ
  have hu : 0 ≤ u := mul_nonneg (mul_nonneg (by norm_num) A.S.pos.le)
    (sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity)
  have hv : 0 ≤ v := mul_nonneg P.κp.le
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp)
  have h₁ : directionNorm A.S.rg.σ A.S.rg.hσ X φ ≤ ((j:ℝ)+1) * pointCost A 1 *
      (Real.exp (u*r^4) * Real.exp (v*r^2)) := by
    refine ht.trans_eq ?_
    unfold u v r
    rw [mul_left_comm _ (_^4),mul_left_comm P.κ (_^2)]
    ring
  refine (pow_le_pow_left₀ (apply_nonneg _ _) h₁ j).trans ?_
  rw [mul_pow,mul_assoc (highCost A j)]
  exact mul_le_mul_of_nonneg_left (scale_power j hu hv) (highCost_nn ..)

def allMonoCost (A : D.Dynamics P ε) (X : Finset Blk) (j : ℕ) :=
  (1+A.S.rg.h)^j * (1+highCost A j) * 2^X.card

lemma absorb_all (A : D.Dynamics P ε) (hx : IsPoly P.L 0 X) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    (directionNorm A.S.rg.σ A.S.rg.hσ X φ + A.S.rg.h)^j *
      (2^X.card * Real.exp (-(D.center P.L ε/4) * quarticOn (blockRegion X) φ)) ≤
        allMonoCost A X j * largeReg P.κ φ := by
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
  have h₆ : 0 ≤ highCost A j := highCost_nn ..
  have hg := zero_le_one.trans h₃
  have hq : max 1 u ^ j ≤ (1 + highCost A j) * E * G := by
    rw [add_mul,one_mul,add_mul]
    rcases le_total 1 u with hu|hu
    · rw [max_eq_right hu]
      exact (trace_all A hx φ j).trans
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
  have hm : (u + A.S.rg.h)^j ≤ (1+A.S.rg.h)^j * ((1 + highCost A j)*E*G) := by
    refine (pow_le_pow_left₀ (by positivity) h j).trans ?_
    rw [mul_pow]; gcongr
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (2:ℝ)^X.card * Real.exp
    (-(D.center P.L ε/4)*Q))).trans ?_
  exact (show _ = allMonoCost A X j * G * (E * H) from by unfold allMonoCost H; ring).le.trans
    (mul_le_of_le_one_right (by unfold allMonoCost; positivity) he)

theorem allMonomial_cost (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hx : IsPoly P.L 0 X)
    {F : V → ℂ} (hf : Regular F)
    (hF : ∀ φ, fieldJet A.S.rg.h F φ ≤
      ENNReal.ofReal ((directionNorm A.S.rg.σ A.S.rg.hσ X φ + A.S.rg.h)^j)) :
    let w := fun φ => F φ * Complex.exp (-potentialAt A g μ 0 X φ)
    Regular w ∧ fieldNorm A.S.rg.h P.κ w ≤ ENNReal.ofReal (allMonoCost A X j) := by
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
  exact ENNReal.ofReal_le_ofReal (absorb_all A hx φ)

theorem allMonomial_mark (hc : A.Critical g μ) (he : P.A*ε ≤ 1)
    (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hx : IsPoly P.L 0 X)
    {F : V → ℂ} (hf : Regular F)
    (hF : ∀ φ, fieldJet A.S.rg.h F φ ≤
      ENNReal.ofReal ((directionNorm A.S.rg.σ A.S.rg.hσ X φ + A.S.rg.h)^j)) :
    ∃ k : Family A, (∀ x ∈ X, Volume.Input A P.κ {x} k) ∧
      (∀ Y, Y ≠ X → ∀ φ, values k Y φ = 0) ∧
      large A 0 0 P.κ (values k) ≤ polymerWeight P.L 0 X * ENNReal.ofReal (allMonoCost A X j) ∧
      ∀ φ : Sm, observable A g μ X (values k) φ = F (restrictSmooth A.S.rg.σ A.S.rg.hσ X φ) := by
  obtain ⟨⟨W,hW⟩,hB⟩ := allMonomial_cost hc he hx hf hF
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
