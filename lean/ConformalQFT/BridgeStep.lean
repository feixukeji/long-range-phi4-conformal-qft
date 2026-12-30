import ConformalQFT.BridgeStepAligned
import ConformalQFT.BridgeStepIntegral
import ConformalQFT.BridgeStepExtract

/-! One periodic continuum RG step with the prescribed shell and coordinate. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local Supported Slice Lift Pol JetBd pCost diskRate diskRadius stepCost
  fibreLoss parent lower periodic_zero)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a] [NeZero P.L]
  (ha : 29 ≤ a) (h : A.S.rg.Adm (A.S.rg.input y)) {γ : Measure Sm}
  (law : Periodic J.D.Γ ((a:ℝ)*P.L) γ)

include ha h law in
theorem step_jet (hm : Integrals (P := P) (ε := ε) a γ P.κ P.κ')
    (he : P.A*ε ≤ 1) (hR : 1 < diskRadius A)
    {K : Activities (a*P.L)} {w : Pol (a*P.L) ℝ} (hl : Local K)
    (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (K Y) (w Y)) (hn : ∀ Y, 0 ≤ w Y)
    (X : Finset (Volume.Site a)) :
    JetBd A.S.rg.h P.κ X (update A J y γ K X)
      (stepCost a P.L (fibreLoss P.L) (pCost A) (diskRate (diskRadius A)) w X) := by
  refine extract_jet A J y ha h hR γ (fun φ => Volume.inNoise (L := P.L) ε φ K) ?_
    (integrated_jet A J y h law hm he hl hk hn) X
  have hf := zero_le_one.trans (Volume.fibreLoss_one P.L)
  refine fun Y => ActBound.nact_nonneg ?_ Y
  rintro (W|i)
  · exact mul_nonneg (pow_nonneg hf _) (hn W)
  exact mul_nonneg hf (Volume.pCost_pos A).le

end
end ConformalQFT.Lattice.Bridge
