import ConformalPhi4.Point.Small

/-! §4 epsilontail。中心区域直接传标量与混合余项。
单位的带源变化由 Change.centered 控制，因而每一层都有 ε 增益。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling FSp Volume EndPoint
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B T K : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {F : Frame A g μ C B} {j : E3 → ℝ} {n : ℕ}

def sourceRate (P : Plan N) := (P.L:ℝ)^(-(7/10:ℝ))
def decayRate (P : Plan N) := (P.L:ℝ)^(-(1/2:ℝ))
def scalarCap (U : PairPlan P) (T : ℝ) := max 1 (max (scalarPrice P) (sourceBound U.src T * T))

lemma rate_budget (U : PairPlan P) (T : ℝ) :
    Abstract.Budget (scalarCap U T) (sourceRate P) (decayRate P) :=
  ⟨le_max_left .., Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _,
    Real.rpow_lt_rpow_of_exponent_lt P.L1 (by norm_num),
    Real.rpow_lt_one_of_one_lt_of_neg P.L1 (by norm_num)⟩

lemma uniform_rates (A : D.Dynamics P ε) :
    Abstract.shell P.L (scalingDimension ε) ≤ sourceRate P ∧
    Abstract.rate P.L (scalingDimension ε) ≤ decayRate P := by
  have hd : 7/10 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  exact ⟨Real.rpow_le_rpow_of_exponent_le P.L1.le (by linarith),
    Real.rpow_le_rpow_of_exponent_le P.L1.le (by unfold Abstract.η; linarith)⟩

private lemma numeric_route {u v c s r K ε : ℝ} (he : 0 < ε)
    (hu : u ≤ r*v + (K*s)*(ε*|c| + v)) :
    u / ε ≤ r * (v/ε) + K*s*(|c| + v/ε) := by
  rw [div_le_iff₀ he]
  refine hu.trans_eq ?_
  field_simp

lemma Change.remainder {b : ℝ} (q : Change F n j b)
    (c : ℝ) (v : A.RealV) :
    A.combined (q.map (c • F.unitR n + v)).val ≤
      b * mass j * (ε * |c| + A.combined v.val) := by
  rw [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower]
  refine (combined_add ..).trans ?_
  rw [combined_smul,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left q.centered (abs_nonneg c))
    (q.mix v)).trans_eq ?_
  ring

def mixedRoute (F : Frame A g μ C B) (n : ℕ) (q : ℕ → Module.End ℝ A.RealV)
    (v : A.RealV) : ℕ → ℝ × A.RealV
  | 0 => (1,v)
  | i+1 =>
    let p := mixedRoute F n q v i
    (p.1 + F.scalarR (n+i) p.2,F.restR (n+i) p.2 + q i (p.1 • F.unitR (n+i) + p.2))

variable (G : F.Context U) (hT : 0 ≤ T) (hj : Located {Δ₀} j) (ht : mass j ≤ T)
  (Q : ∀ i, Change F (n+i) (Initial.sourceAt P.L (scalingDimension ε) j i)
    (sourceBound U.src T))

lemma source_cap (A : D.Dynamics P ε) (hT : 0 ≤ T) (ht : mass j ≤ T) (i : ℕ) :
    mass (Initial.sourceAt P.L (scalingDimension ε) j i) ≤ T * sourceRate P ^ i := by
  rw [Initial.sourceAt_mass P.odd.pos,mul_comm]
  exact mul_le_mul ht (pow_le_pow_left₀ (Initial.shell_bounds A).1.le
    (uniform_rates A).1 i) (pow_nonneg (Initial.shell_bounds A).1.le i) hT

include G hT ht in
theorem mixed_recursion (v : A.RealV) :
    let p := F.mixedRoute n (fun i => (Q i).map) v
    Abstract.ScalarStep (scalarCap U T) (sourceRate P) (decayRate P) ε
      (fun i => (p i).1) (fun i => A.combined (p i).2.val / ε) := by
  intro p
  have he := A.S.small.range.1
  have hb := rate_budget U T
  have hK : scalarPrice P ≤ scalarCap U T := (le_max_left ..).trans (le_max_right ..)
  have hB : sourceBound U.src T * T ≤ scalarCap U T := (le_max_right ..).trans (le_max_right ..)
  have h₀ (i : ℕ) : 0 ≤ A.combined (p i).2.val := combined_nn _
  refine ⟨fun i => div_nonneg (h₀ i) he.le,fun i => ?_,fun i => ?_⟩
  · change |(p i).1 + F.scalarR (n+i) (p i).2 - (p i).1| ≤ _
    rw [add_sub_cancel_left]
    refine (F.scalar_bounds G.scalar (n+i) (p i).2).1.trans
      ((mul_le_mul_of_nonneg_right hK (h₀ i)).trans ?_)
    rw [mul_add,mul_right_comm ε,mul_div_cancel₀ _ he.ne',mul_comm _ (scalarCap U T)]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg he.le hb.kn)
      (mul_nonneg (pow_nonneg hb.pos.le _) (abs_nonneg _)))
  · apply numeric_route he
    have hh := (sourceBound_pos U.src T).le
    have hs := (F.scalar_bounds G.scalar (n+i) (p i).2).2.2.2
    have hm := (Q i).remainder (p i).1 (p i).2
    have hq := mul_le_mul_of_nonneg_left (source_cap A hT ht i) hh
    rw [← mul_assoc] at hq
    have hg := hq.trans (mul_le_mul_of_nonneg_right hB (pow_nonneg hb.pos.le _))
    change A.combined (F.restR (n+i) (p i).2 + (Q i).map
      ((p i).1 • F.unitR (n+i) + (p i).2)).val ≤ _
    rw [Submodule.coe_add]
    exact (combined_add ..).trans (add_le_add
      (hs.trans (mul_le_mul_of_nonneg_right (uniform_rates A).2 (h₀ i)))
      (hm.trans (mul_le_mul_of_nonneg_right hg
        (add_nonneg (mul_nonneg he.le (abs_nonneg _)) (h₀ i)))))

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
