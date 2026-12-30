import ConformalPhi4.WardWickScaled

/-! Local Cauchy bounds for holomorphic paths of exponential weights.
The same parameter is used for every field, direction and order. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 950000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ d : ℝ} {q : Option ℝ}

variable {F : ℂ → Field σ hσ X → ℂ}

theorem EntireJet.probe_jet (H : EntireJet 9 F) (d : ℝ) (φ : Field σ hσ X) (h : ℝ) :
    fieldJet h (F 1 - F 0) φ ≤ probe d (fun z => fieldJet h (F z) φ) := by
  let c (j : ℕ) := ENNReal.ofReal (h ^ j / j.factorial)
  let A (j : ℕ) (z : ℂ) := sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ j (F z) φ)
  refine le_trans ?_ (probe_sum (d := d) (range 10) (fun j z => c j * A j z))
  unfold fieldJet activityJet
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hj)
  refine le_trans ?_ (probe_mul (A := A j) (c j) ENNReal.ofReal_ne_top)
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [iteratedFDeriv_sub_apply
    ((H.smooth 1).of_le (by exact_mod_cast hj')).contDiffAt
    ((H.smooth 0).of_le (by exact_mod_cast hj')).contDiffAt]
  apply iSup_le
  intro f
  let g (k : Fin j) := (f k).val
  refine (probe_single ((H.diff j hj' φ g).differentiableOn)).trans (probe_mono fun z => ?_)
  exact le_iSup (fun u => ENNReal.ofReal ‖iteratedFDeriv ℝ j (F z) φ fun k => (u k).val‖) f


theorem EntireJet.probe_field (H : EntireJet 9 F) (d h κ : ℝ) :
    fieldNorm h κ (F 1 - F 0) ≤ probe d (fun z => fieldNorm h κ (F z)) := by
  refine iSup_le fun φ => ?_
  let c := (ENNReal.ofReal (largeReg κ φ))⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [div_eq_mul_inv, mul_comm]
  refine (mul_le_mul_of_nonneg_left (H.probe_jet d φ h) zero_le).trans
    ((probe_mul c hc).trans (probe_mono fun z => ?_))
  unfold c
  rw [mul_comm, ← div_eq_mul_inv]
  exact le_iSup (fun ψ => fieldJet h (F z) ψ / ENNReal.ofReal (largeReg κ ψ)) φ

theorem EntireJet.cost (H : EntireJet 9 F) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hf : ∀ z ∈ lineDisk d, localCost h q (F z) ≤ 8) :
    localCost h q (F 1 - F 0) ≤ ENNReal.ofReal (32 * d) := by
  have hp := probe_bound (A := fun z => localCost h q (F z)) hd hd' (by norm_num : (0:ℝ) ≤ 8)
    (fun z hz => by simpa using hf z hz)
  rw [show (4:ℝ)*8 = 32 by norm_num] at hp
  cases q with
  | none => exact (H.probe_jet d 0 h).trans hp
  | some k => exact (H.probe_field d h k).trans hp

lemma localCost_const {f : Field σ hσ X → ℂ} (hf : Regular f) (a : ℂ) :
    localCost h q (fun x => a * f x) ≤ ENNReal.ofReal ‖a‖ * localCost h q f := by
  obtain ⟨J,rfl⟩ := hf
  cases q with
  | none => exact fieldJet_smul_le a J h 0
  | some k => exact fieldNorm_smul_le h k a J

namespace Weights

def path (U V : Field σ hσ X → ℂ) (z : ℂ) (φ : Field σ hσ X) :=
  Complex.exp (-U φ + z * (U φ - V φ))

theorem path_entire {U V : Field σ hσ X → ℂ} (hu : Regular U) (hv : Regular V) :
    EntireJet 9 (path U V) :=
  (hu.neg.fixed.add ((EntireJet.scalar differentiable_id).mul (hu.sub hv).fixed)).exp

theorem path_cost {U V : Field σ hσ X → ℂ} (hu : Regular U) (hv : Regular V)
    (hd : 0 < d) (hd' : d ≤ 1/2)
    (hf : ∀ z ∈ lineDisk d, localCost h q (path U V z) ≤ 8) :
    localCost h q (fun φ => Complex.exp (-V φ) - Complex.exp (-U φ)) ≤
      ENNReal.ofReal (32 * d) := by
  have he : (fun φ => Complex.exp (-V φ) - Complex.exp (-U φ)) = path U V 1 - path U V 0 := by
    funext φ
    simp only [Pi.sub_apply,path,one_mul,zero_mul,add_zero,neg_add_cancel_left,sub_eq_add_neg]
  rw [he]
  exact (path_entire hu hv).cost hd hd' hf

end Weights
end
end ConformalPhi4.BMS
