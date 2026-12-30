import ConformalPhi4.Point.Depth

/-! §4 末尾的括号小量无需另外假设。深度一的展开及两深度尾界已经足够。
只在这一深度估计二、四次积分，不要求它们对红外长度一致。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC Flow.FC.DCutoff Dynamics Limit BMS Volume

open Dynamics.Frame (couplingPrice)
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ B C : ℝ} {A : D.Dynamics P ε} {ν : Law}
  {U : PairPlan P} {F : Dynamics.Frame A g μ C B}

lemma missing_one (A : D.Dynamics P ε) :
    D.P (scalingDimension ε) 0 1 0 - D.P (scalingDimension ε) ((P.L:ℝ)^1)⁻¹ 1 0 =
      Initial.missing A := by
  have h := (Wick.split A.J.D).trans (Initial.missing_eq A)
  rw [A.wick,A.gamma] at h
  rw [pow_one]; exact h

private lemma scalar_correction {a b t u v x y d X Y : ℝ} (ha : 0 ≤ a)
    (hu : |u| ≤ a) (hv : |v| ≤ a) (ht : |t| ≤ 1)
    (hb : |d| ≤ b) (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |t^2 * ((6*d*u - v)*x) - t^4 * (u*y)| ≤ ((6*b+1)*X+Y)*a := by
  have hb' := (abs_nonneg _).trans hb
  have hx' := (abs_nonneg _).trans hx
  have ht' (k : ℕ) : |t^k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
  have hm : |6*d*u - v| ≤ 6*b*a+a := by
    refine (abs_sub _ _).trans (add_le_add ?_ hv)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    gcongr
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul (t^4)]
  refine (add_le_add (mul_le_of_le_one_left (abs_nonneg _) (ht' 2))
    (mul_le_of_le_one_left (abs_nonneg _) (ht' 4))).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hm hx (abs_nonneg _) (by positivity))
    (mul_le_mul hu hy (abs_nonneg _) ha)).trans_eq ?_
  ring

theorem correction_one (D : DCutoff) (P : Plan N) :
    ∃ J : ℝ, ∀ {ε g μ B C : ℝ} {A : D.Dynamics P ε} (_F : Dynamics.Frame A g μ C B)
      (n : ℕ) (t : ℝ), |t| ≤ 1 → |correction A g μ n 1 t| ≤ J*ε := by
  obtain ⟨R,M,h⟩ := Initial.boundedTest_of_compact (localTest_cpt D)
  let X := Initial.secondCap D P R M
  let Y := Initial.amplitudeBound D P M ^ 2 * X
  refine ⟨((6 * D.supD [] + 1) * X + Y) * couplingPrice P,?_⟩
  intro ε g μ B C A F n t ht
  let H := Initial.probeMean A (localTest D) n
  have hx : (∫ x, H x ^ 2) ≤ X := Initial.second_le A h n
  have hy : (∫ x, H x ^ 4) ≤ Y := by
    have hi (k : ℕ) (hk : k ≠ 0) : Integrable (fun x => H x ^ k) :=
      Initial.probe_integrable A h.compact n hk
    have he (x : R3) : H x ^ 4 ≤ Initial.amplitudeBound D P M ^ 2 * H x ^ 2 := by
      have hb : |H x| ≤ Initial.amplitudeBound D P M := Initial.probe_small A h n x
      rw [show H x ^ 4 = (H x ^ 2) * (H x ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hb.trans (le_abs_self _))) (sq_nonneg _)
    refine (integral_mono (hi 4 (by decide)) ((hi 2 (by decide)).const_mul _) he).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have hcost := Frame.coupling_price (F := F) n
  have hg := (Complex.abs_re_le_norm _).trans
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hcost)
  have hm := (Complex.abs_re_le_norm _).trans
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hcost)
  have he : fullMean A n 1 = H := by unfold fullMean; rw [pow_one]; rfl
  rw [correction,quadraticTerm,mainCoefficient,he,missing_one A,mul_assoc _ (couplingPrice P)]
  exact scalar_correction ((abs_nonneg _).trans hg) hg hm ht (Initial.missing_bound A)
    (by rwa [abs_of_nonneg (integral_nonneg fun x => sq_nonneg (H x))])
    (by rwa [abs_of_nonneg (integral_nonneg fun x => by positivity)])

theorem small_of_tail (D : DCutoff) (P : Plan N) (E T r : ℝ) :
    ∃ K : ℝ, ∀ {ε g μ B C : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
      {U : PairPlan P} {ν : Law} (d : PointCase F U ν),
      BracketExpansion A g μ d.data.vol 1 E → BracketTail D P ε d.data.vol T r →
      BracketSmall D P ε d.data.vol K := by
  obtain ⟨J,hJ⟩ := correction_one D P
  refine ⟨T*2*r + |E| + J,?_⟩
  intro ε g μ B C A F U ν d he ht n m hm t h
  have h₁ := ht n 1 m le_rfl hm t h
  norm_num at h₁
  have h₂ := he n t h
  have h₃ := hJ F n t (by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl <;> norm_num)
  have hp := A.S.small.range.1
  have h₄ : E*ε^2 ≤ |E| * ε := mul_le_mul (le_abs_self _) (by nlinarith [A.S.small.range.2])
    (sq_nonneg _) (abs_nonneg _)
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end
end ConformalPhi4.Point
