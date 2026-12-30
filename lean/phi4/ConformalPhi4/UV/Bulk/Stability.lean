import ConformalPhi4.UV.Bulk.Growth

/-! 用 B11 的两倍抽取参数，将一半 B3 保留给全场多项式。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {l : Blk} {T : Sets}
local notation "U" => Space (singleton l)

lemma value_le (f : Space X → ℂ) (h : ℝ) (φ : Space X) :
    ENNReal.ofReal ‖f φ‖ ≤ fieldJet h f φ := by
  have ha := single_le_sum
    (f := fun n => ENNReal.ofReal (h ^ n / n.factorial) *
      sharp (directionNorm 6 (by decide) X) (iteratedFDeriv ℝ n f φ))
    (fun _ _ => zero_le) (show 0 ∈ range 10 by decide)
  simpa only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,ENNReal.ofReal_one,one_mul,
    Projection.sharp_zero_exact] using! ha

lemma pair_half {u w : ℂ} {R Q : ℝ}
    (hu : ‖Complex.exp u‖ ≤ 2 * Real.exp (-(Q/4)))
    (hw : ‖Complex.exp (u+2*w)‖ ≤ 4 * Real.exp R) :
    ‖Complex.exp (u+w)‖ ≤ 4 * Real.exp (R/2 - Q/8) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),← norm_pow,pow_two,← Complex.exp_add,
    show u+w+(u+w) = u+(u+2*w) by ring,Complex.exp_add,norm_mul]
  refine (mul_le_mul hu hw (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_mul_mul_comm,← Real.exp_add]
  push_cast
  rw [show -(Q/4)+R = 2*(R/2-Q/8) by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le

def coarse (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (φ : U) :=
  coarsePotential P.L ε I.D.cov (O.x k).g (O.x k).m φ

def sumF (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (T : Sets) (φ : U) :=
  ∑ W ∈ T, (stepF₀ P.L ε I.D.cov I.M.P (O.x k) W l + stepF₁ P.L ε I.D.cov I.M.P (O.x k) W l φ)

def logPart (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (T : Sets) (φ : U) :=
  -coarse O I k φ + sumF O I k T φ

lemma coarse_le (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (he : P.A*ε ≤ 1) (φ : U) :
    ‖Complex.exp (-coarse O I k φ)‖ ≤
      2 * Real.exp (-(O.S.gbar * quarticOn (blockRegion {l}) φ/4)) := by
  have hi := ((estimate O I).stability {l} l.lev (by simp) (blockRegion {l}) (region_meas _)
    (Set.Subset.refl _) _ _ (O.coupling6 he k)).2.2
  rw [potential_full] at hi
  have hh := (value_le (fun ψ : U => Complex.exp (-coarse O I k ψ)) O.S.rg.h φ).trans
    (stableJet hi φ)
  rw [card_singleton,pow_one,show -(O.S.gbar/4)*quarticOn (blockRegion {l}) φ =
    -(O.S.gbar * quarticOn (blockRegion {l}) φ / 4) by ring] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

lemma twice_le (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (hr : O.S.gbar ≤ P.cL)
    (hl : l.lev = 1) (ht : T ⊆ Flow.sm P.L l) (φ : U) :
    ‖Complex.exp (-coarse O I k φ + 2*sumF O I k T φ)‖ ≤ 4 * largeReg P.κ φ := by
  let z := fun W => if W ∈ T then (-2:ℂ) else 0
  have hz (W) (_ : W ∈ Flow.sm P.L l) : ‖z W‖ ≤ 2 * (P.cL * O.S.gbar⁻¹) := by
    have hu : 1 ≤ P.cL * O.S.gbar⁻¹ := by
      rw [← div_eq_mul_inv]; exact (one_le_div O.S.pos).mpr hr
    unfold z; split <;> norm_num <;> linarith
  have hs := ((I.H.extractionStability _ _ (by norm_num) (by norm_num) (O.adm k)).2.2.1 l hl).2 z hz
  let F := fun (ψ : U) (W : Finset Blk) => stepF₀ P.L ε I.D.cov I.M.P (O.x k) W l +
    stepF₁ P.L ε I.D.cov I.M.P (O.x k) W l ψ
  have eq : (fun ψ : U => Complex.exp (-coarse O I k ψ + 2*sumF O I k T ψ)) =
      fun ψ => Complex.exp (-coarse O I k ψ - ∑ W ∈ Flow.sm P.L l, z W * F ψ W) := by
    funext ψ
    have he : (Flow.sm P.L l).filter (· ∈ T) = T := by
      ext W; rw [mem_filter]; exact and_iff_right_of_imp (fun h => ht h)
    simp only [z,ite_mul,zero_mul,← sum_filter,he,← mul_sum,neg_mul,sum_neg_distrib,sub_neg_eq_add]
    rfl
  have hv : fieldNorm O.S.rg.h P.κ (fun ψ : U =>
      Complex.exp (-coarse O I k ψ + 2*sumF O I k T ψ)) ≤ 4 := by rw [eq]; exact hs
  have h := (value_le _ O.S.rg.h φ).trans ((fieldJet_le_fieldNorm_mul _ _ _ _).trans
    (mul_le_mul_of_nonneg_right hv zero_le))
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.exp_pos _).le)).mp
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  exact h

theorem part_le (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (hr : O.S.gbar ≤ P.cL)
    (he : P.A*ε ≤ 1) (hl : l.lev = 1) (ht : T ⊆ Flow.sm P.L l) (φ : U) :
    ‖Complex.exp (logPart O I k T φ)‖ ≤ 4 * allowance O φ :=
  pair_half (coarse_le O I k he φ) (twice_le O I k hr hl ht φ)

def LogComparison (O : Orbit P ε) (J : O.S.rg.Shell) :=
  ∃ a ≥ (1:ℝ), ∀ d > (0:ℝ), ∀ᶠ k in atTop, ∀ l : Blk, l.lev = 1 →
    ∀ T ⊆ Flow.sm P.L l, ∀ φ : Space {l}, JetPair O.S.rg.h d (a * size φ ^ 4) φ
      (logPart O (O.J k) k T) (logPart O J k T)

theorem LogComparison.single (h : LogComparison O J) (hr : O.S.gbar ≤ P.cL)
    (he : P.A*ε ≤ 1) : SingleComparison O J := by
  obtain ⟨a,ha,H⟩ := h
  refine ⟨expCost O a 4,expCost_nn O _ (by norm_num),fun d hd => ?_⟩
  filter_upwards [H d hd] with k hk l hl T ht φ
  have hx : IsPoly P.L 1 {l} := ⟨Step.conn_singleton _ _,by simpa using hl⟩
  exact stabilized O hx (by simp) ha (by norm_num) hd.le (hk l hl T ht φ)
    (part_le O _ _ hr he hl ht φ) (part_le O _ _ hr he hl ht φ)

end
end ConformalPhi4.Flow.FC.UV.Bulk
