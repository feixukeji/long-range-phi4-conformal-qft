import ConformalQFT.BridgePassSource

/-! The fixed marginal has all the moments needed by the finite
recursion. Both regulator parameters are kept in their plan units. -/
namespace ConformalQFT.Lattice.Bridge.Pass
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh.Quotient.Ordinary (weight weight_prod)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
set_option Elab.async false

lemma weight_meas (κ α : ℝ) (X : Finset Blk) : Measurable (weight κ α X) := by
  have h (x : Blk) : Volume.Reads x (fun ζ : Sm => ζ) :=
    fun y _ => Volume.eval_meas (DCutoff.euclid y)
  change Measurable fun ζ => weight κ α X ζ
  simp only [weight_prod]
  exact Finset.measurable_prod X fun x _ => Volume.Mode.fluct.meas 6 (3*κ) α 0 (h x)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}

lemma strength_pos (P : Plan N) (ε : ℝ) : 0 < fluctuationStrength P.L ε P.κ' := by
  have := P.κ'p
  have := zero_lt_one.trans P.L1
  unfold fluctuationStrength
  positivity

lemma weight_six (P : Plan N) (ε : ℝ) (X : Finset Blk) (ζ : Sm) :
    ‖weight P.κ (fluctuationStrength P.L ε P.κ') X ζ ^ 3‖^2 ≤
      fluctReg (81*P.κ) (fluctuationStrength P.L ε (81*P.κ')) (Mesh.restrict X ζ) := by
  simp only [Real.norm_eq_abs,sq_abs,weight,fluctReg,largeReg,← Real.exp_add,
    ← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  rw [show fluctuationStrength P.L ε (81*P.κ') = 81*fluctuationStrength P.L ε P.κ' by
    unfold fluctuationStrength; ring]
  linarith only [mul_nonneg P.κp.le (CubeSobolev.gradient_nn (Mesh.restrict X ζ)),
    mul_nonneg (strength_pos P ε).le (CubeSobolev.mass_nn (Mesh.restrict X ζ))]

theorem moments (hb : Volume.Boosted P 81) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (D : CovarianceData N.K₁ 6 P.L e) (M : FluctuationLaw D),
      Mesh.Quotient.Ordinary.Moments P.κ (fluctuationStrength P.L e P.κ') (fun _ => M.P) := by
  obtain ⟨K,B,G,e,he,h⟩ := hb
  filter_upwards [Ioc_mem_nhdsGT he] with ε hε D M X hx n
  have hl := h ε hε (P.A*ε) ⟨mul_pos P.Ap hε.1,le_rfl⟩ D M
  have hr := hl.regulator X 0 hx 0
  have hm := ((weight_meas P.κ (fluctuationStrength P.L ε P.κ') X).pow_const 3).norm.pow_const 2
  have hi := hr.2.1.mono' hm.aestronglyMeasurable (ae_of_all _ fun ζ => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact weight_six P ε X ζ)
  exact ⟨hi,(integral_mono hi hr.2.1 (weight_six P ε X)).trans hr.2.2.2.2.1⟩

end
end ConformalQFT.Lattice.Bridge.Pass
