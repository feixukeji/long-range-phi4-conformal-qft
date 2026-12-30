import ConformalPhi4.Point.DoubleStep

/-! 用真实的无源末端泛函传播混合余项。放大因子只依赖于固定深度。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling Classical Volume EndPoint FSp Initial
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B T a b c : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {n : ℕ}
  {F : Frame A g μ C B} {U : PairPlan P}

theorem wide_flow (G : F.Context U) (n m : ℕ) :
    ∃ L : Module.End ℝ (WideSpace A), ∀ v,
      (L v).val = Initial.propagate A g μ n 0 v.val m ∧
      mixed A 0 (2*P.κ) (L v).val ≤ ENNReal.ofReal (widePrice U ^ m) * mixed A 0 (2*P.κ) v.val := by
  induction m with
  | zero => exact ⟨LinearMap.id,fun _ => ⟨rfl,by rw [pow_zero,ENNReal.ofReal_one,one_mul]; exact le_rfl⟩⟩
  | succ m ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨S,hS⟩ := wide_operator G (n+m)
    refine ⟨S.comp L,fun v => ?_⟩
    rw [LinearMap.comp_apply]
    refine ⟨?_,(hS (L v)).2.trans ((mul_le_mul_of_nonneg_left (hL v).2 zero_le).trans_eq ?_)⟩
    · rw [(hS _).1,(hL _).1,Initial.propagate,source_zero]; rfl
    rw [pow_succ',ENNReal.ofReal_mul (wide_pos U).le,mul_assoc]

theorem wide_terminal (G : F.Context U) (k : ℕ) :
    ∃ R : WideSpace A →ₗ[ℝ] ℝ, ∀ v, R v = (terminal A g μ k v.val).re ∧
      ENNReal.ofReal |R v| ≤ Volume.star A 0 0 v.val := by
  have hs (v : WideSpace A) := terminal_error (G.links.input.bound k) (y := Δ₀) rfl
    (Anchored.spec v).support (Anchored.spec v).anchor (apply_nonneg _ _) (Anchored.star_eq v).symm.le
  let f := fun v : WideSpace A => (terminal A g μ k v.val).re
  refine ⟨⟨⟨f,?_⟩,?_⟩,fun v => ⟨rfl,?_⟩⟩
  · intro v u
    simp only [f,EndPoint.terminal,terminalSum,Submodule.coe_add,Pi.add_apply,add_mul]
    rw [Summable.tsum_add (hs v).1 (hs u).1,Complex.add_re]
  · intro a v
    change f (a • v) = a • f v
    simp only [f,EndPoint.terminal,terminalSum,Submodule.coe_smul_of_tower,Pi.smul_apply,Complex.real_smul,
      smul_eq_mul,mul_assoc]
    rw [tsum_mul_left,Complex.re_ofReal_mul]
  exact (ENNReal.ofReal_le_ofReal ((Complex.abs_re_le_norm _).trans (hs v).2)).trans_eq
    (Anchored.star_eq v)

theorem wide_read (G : F.Context U) (n m : ℕ) :
    ∃ R : WideSpace A →ₗ[ℝ] ℝ, ∀ v, R v = finalValue A g μ n m 0 v.val ∧
      ENNReal.ofReal |R v| ≤ ENNReal.ofReal (widePrice U ^ m) * mixed A 0 (2*P.κ) v.val := by
  obtain ⟨L,hL⟩ := wide_flow G n m
  obtain ⟨R,hR⟩ := wide_terminal G (n+m)
  refine ⟨R.comp L,fun v => ?_⟩
  rw [LinearMap.comp_apply,(hR _).1,finalValue,(hL _).1]
  rw [← (hL v).1,← (hR (L v)).1]
  exact ⟨rfl,(hR _).2.trans ((le_max_left ..).trans (hL _).2)⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame

namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp Limit
open Dynamics.Frame
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C B} {ν : Law} {r m : ℕ}

/-- 五点差分除以步长比例前的余项，其中 c 为 3/2 乘四次主项。 -/
def fourthError {E : Type} [AddCommGroup E] [Module ℝ E] (w : ℝ → E) (c : ℝ) : E :=
  w 1 + w (-1) - (4:ℝ) • (w (1/2) + w (-(1/2))) + (6+c) • w 0

lemma fourthError_map {E : Type} [AddCommGroup E] [Module ℝ E]
    (R : E →ₗ[ℝ] ℝ) (w : ℝ → E) (c : ℝ) :
    R (fourthError w c) = fourth (fun t => R (w t)) + c * R (w 0) := by
  simp only [fourthError,fourth,map_add,map_sub,map_smul,smul_eq_mul]
  ring

def markError (A : D.Dynamics P ε) (g μ : ℝ) (n m r : ℕ) :=
  fourthError (fullSeed A g μ n m r) ((3/2) * mainCoefficient A g μ n m)

def MarkEstimate (A : D.Dynamics P ε) (g μ : ℝ) (m r : ℕ) (J : ℝ) :=
  ∀ n, (∀ t, ∃ v : WideSpace A, v.val = fullSeed A g μ n m r t) ∧
    mixed A 0 (2*P.κ) (markError A g μ n m r) ≤ ENNReal.ofReal (J*ε^2)

theorem fourth_of_marks (d : WardCase F U ν) (hr : (P.L:ℝ)^m + 2 ≤ (r:ℝ))
    {J : ℝ} (hJ : 0 ≤ J) (h : MarkEstimate A g μ m r J) :
    FourthEstimate A g μ d.data.vol m (widePrice U ^ m * J / 2) := by
  intro n
  obtain ⟨R,hR⟩ := wide_read d.ctx n m
  choose v hv using (h n).1
  let c := (3/2) * mainCoefficient A g μ n m
  have he : (fourthError v c).val = markError A g μ n m r := by
    simp only [markError,fourthError,Submodule.coe_add,Submodule.coe_sub,
      Submodule.coe_smul_of_tower,hv,c]
  have hs := (hR (fourthError v c)).2
  rw [he] at hs
  have hb := hs.trans (mul_le_mul_of_nonneg_left (h n).2 zero_le)
  have hp := pow_nonneg (wide_pos U).le m
  rw [← ENNReal.ofReal_mul hp,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
  rw [fourthError_map] at hb
  simp_rw [fun t => (hR (v t)).1,hv] at hb
  rw [fourth_value d hr,← bracket_full d hr,bracket_zero, mul_one] at hb
  unfold c at hb
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb]

end
end ConformalPhi4.Point
