import ConformalPhi4.BMSProbeJet
import ConformalPhi4.BMS.NormAlgebra

/-! Cauchy bounds for both remainder norms at arbitrary derivative order.
The finite tests retain the sum over orders before taking the field and
polymer suprema. -/

namespace ConformalQFT.Lattice.Mesh
open ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal
open private BMS.JetLine.polymer from ConformalPhi4.BMSProbeJet

theorem cauchy_both {n L i σ : ℕ} {hσ : 2 ≤ σ} {R : ℂ → RemainderData σ hσ}
    {d h t κ M N : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hl : ∀ X, IsPoly L i X → ContDiff ℝ n (R 0 X))
    (hr : ∀ X, IsPoly L i X → ContDiff ℝ n (R 1 X))
    (hdiff : ∀ X, IsPoly L i X → ∀ (φ : BMS.Field σ hσ X) (j : ℕ), j ≤ n →
      ∀ f : Fin j → BMS.Field σ hσ X,
        AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ j (R z X) φ f) (lineDisk d))
    (hf : ∀ z ∈ lineDisk d, BMS.Order.globalFieldNorm n L i 0 h κ (R z) ≤ ENNReal.ofReal M)
    (hz : ∀ z ∈ lineDisk d, BMS.Order.globalZeroNorm n L i 0 t (R z) ≤ ENNReal.ofReal N) :
    BMS.Order.globalFieldNorm n L i 0 h κ (R 1 - R 0) ≤ ENNReal.ofReal (4*M*d) ∧
    BMS.Order.globalZeroNorm n L i 0 t (R 1 - R 0) ≤ ENNReal.ofReal (4*N*d) := by
  have hjet (X) (hx : IsPoly L i X) (φ : BMS.Field σ hσ X) (r : ℝ) :
      BMS.Order.fieldJet n r ((R 1 - R 0) X) φ ≤
        probe d (fun z => BMS.Order.fieldJet n r (R z X) φ) := by
    let c (j : ℕ) := ENNReal.ofReal (r ^ j / j.factorial)
    let A (j : ℕ) (z : ℂ) := sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ j (R z X) φ)
    refine le_trans ?_ (probe_sum (d := d) (Finset.range (n+1)) (fun j z => c j * A j z))
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine le_trans ?_ (probe_mul (A := A j) (c j) ENNReal.ofReal_ne_top)
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [Pi.sub_apply, iteratedFDeriv_sub_apply
      ((hr X hx).of_le (by exact_mod_cast hj')).contDiffAt
      ((hl X hx).of_le (by exact_mod_cast hj')).contDiffAt]
    refine iSup_le fun f => ?_
    let g (k : Fin j) := (f k).val
    refine (probe_single (hdiff X hx φ j hj' g).differentiableOn).trans (probe_mono fun z => ?_)
    exact sharp_eval_le _ g (fun k => (f k).property)
  have hfield (X) (hx : IsPoly L i X) :
      BMS.Order.fieldNorm n h κ ((R 1 - R 0) X) ≤
        probe d (fun z => BMS.Order.fieldNorm n h κ (R z X)) := by
    refine iSup_le fun φ => ?_
    let c := (ENNReal.ofReal (largeReg κ φ))⁻¹
    have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [div_eq_mul_inv, mul_comm]
    refine (mul_le_mul_of_nonneg_left (hjet X hx φ h) zero_le).trans
      ((probe_mul c hc).trans (probe_mono fun z => ?_))
    unfold c
    rw [mul_comm, ← div_eq_mul_inv]
    exact le_iSup (fun ψ => BMS.Order.fieldJet n h (R z X) ψ / ENNReal.ofReal (largeReg κ ψ)) φ
  exact ⟨(BMS.JetLine.polymer (R := R) (fun _ => BMS.Order.fieldNorm n h κ) 0 hfield).trans
    (BMS.probe_bound hd hd' hm hf),
    (BMS.JetLine.polymer (R := R) (fun _ => BMS.Order.zeroFieldNorm n t) 0
      (fun X hx => hjet X hx 0 t)).trans (BMS.probe_bound hd hd' hn hz)⟩

end ConformalQFT.Lattice.Mesh
