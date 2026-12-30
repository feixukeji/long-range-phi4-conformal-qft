import ConformalPhi4.WardBulkCollect

/-! Real linearity of the block insertion, including the derivative
of Q and the change of its potential. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}
open Dichotomy
open BMS.Wick Volume EndPoint FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
variable {X : Finset Blk} {y : Blk} {n : ℕ} (hX : IsPoly P.L 0 X)
  (H : A.Critical g m) (he : ModeReady P ε) {x : A.Tangent} (hx : ‖x‖ ≤ 1/10)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
open private potential_add from ConformalPhi4.BMSPotentialUpdate
variable (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
  (v u : A.Tangent) (c : ℝ)

lemma dotG_add : dotG A (u + c • v) = dotG A u + c * dotG A v := by
  change ((A.S.rg.a*(u.2.1+c*v.2.1):ℝ):ℂ) = _
  simp only [dotG,Complex.ofReal_add,Complex.ofReal_mul]
  ring

lemma dotM_add : dotM A (u + c • v) = dotM A u + c * dotM A v := by
  change ((A.S.rg.b*(u.1+c*v.1):ℝ):ℂ) = _
  simp only [dotM,Complex.ofReal_add,Complex.ofReal_mul]
  ring

lemma dotR_add : dotR A (u + c • v) = dotR A u + c • dotR A v := by
  change A.S.rg.r • (u.2.2+c • v.2.2) = A.S.rg.r • u.2.2 + c • A.S.rg.r • v.2.2
  exact (smul_add A.S.rg.r u.2.2 (c • v.2.2)).trans
    (congrArg (A.S.rg.r • u.2.2 + ·) (smul_comm A.S.rg.r c v.2.2))

lemma dotPotential_add (t : ℝ) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    potential Set.univ (dotG A (u+c • v)) (dotM A (u+c • v)) t φ =
      potential Set.univ (dotG A u) (dotM A u) t φ +
        c * potential Set.univ (dotG A v) (dotM A v) t φ := by
  rw [dotG_add,dotM_add,← potential_add,potential_scale]

lemma dotCell_add (y : Blk) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ {y}) :
    dotCell A g m n (u+c • v) y φ = dotCell A g m n u y φ + c * dotCell A g m n v y φ := by
  unfold dotCell cellChange
  rw [dotPotential_add]
  ring

lemma dotQ_add (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    dotQ A g m n (u+c • v) X φ = dotQ A g m n u X φ + c * dotQ A g m n v X φ := by
  unfold dotQ qChange cellChange
  rw [dotPotential_add,dotG_add]
  ring

lemma dotK_add (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    dotK A g m n (u+c • v) X φ = dotK A g m n u X φ + c * dotK A g m n v X φ := by
  simp only [dotK,Pi.add_apply,dotQ_add,dotR_add,Submodule.coe_add,Submodule.coe_smul_of_tower,
    Pi.smul_apply,Complex.real_smul]
  ring

lemma blockData_add (y : Blk) :
    blockData A g m n y (u+c • v) =
      blockData A g m n y u + c • blockData A g m n y v := by
  funext X φ
  simp only [blockData,Pi.add_apply,cellInsertion,share,Pi.smul_apply,
    Complex.real_smul,dotCell_add,dotK_add]
  split_ifs <;> ring

def blockLine (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) :
    A.Tangent →ₗ[ℝ] Data A where
  toFun := blockData A g m n y
  map_add' u v := by
    have h := blockData_add A g m n v u 1 y
    erw [one_smul,one_smul] at h
    exact h
  map_smul' c v := by
    have h := blockData_add A g m n v 0 c y
    have hz : blockData A g m n y 0 = 0 := by
      have h₁ := blockData_add A g m n 0 0 1 y
      erw [one_smul,zero_add,one_smul] at h₁
      exact (add_left_cancel (h₁.symm.trans (add_zero _).symm))
    erw [zero_add,hz,zero_add] at h
    exact h

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
