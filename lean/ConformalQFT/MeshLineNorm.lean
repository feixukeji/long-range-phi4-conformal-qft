import ConformalQFT.MeshLine
import ConformalPhi4.BMS.NormAlgebra

/-! Support, symmetries and both order-`n` norms on the affine line
through two mesh inputs. The direction is the difference of the remainders. -/

namespace ConformalQFT.Lattice.Mesh
open ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.StepReg
open scoped ENNReal
open private BMS.Order.jet_pm from ConformalPhi4.BMS.NormAlgebra

theorem line_norm {σ n L : ℕ} {hσ : 2 ≤ σ} {h t κ : ℝ} (hh : 0 < h) (ht : 0 < t)
    (u v : Input σ hσ) (hs : SupportedOnPolymers L 0 u.R) (hs' : SupportedOnPolymers L 0 v.R)
    (hu : RemainderSymmetry L 0 u.R) (hv : RemainderSymmetry L 0 v.R)
    (hr : ∀ X, IsPoly L 0 X → Reg n (u.R X)) (hr' : ∀ X, IsPoly L 0 X → Reg n (v.R X))
    (z : ℂ) :
    let R := (u.line (v.diff u) z).R
    let S := v.R - u.R
    SupportedOnPolymers L 0 R ∧ RemainderSymmetry L 0 R ∧ (∀ X, IsPoly L 0 X → Reg n (R X)) ∧
    BMS.Order.globalFieldNorm n L 0 0 h κ R ≤ BMS.Order.globalFieldNorm n L 0 0 h κ u.R +
      ENNReal.ofReal ‖z‖ * BMS.Order.globalFieldNorm n L 0 0 h κ S ∧
    BMS.Order.globalZeroNorm n L 0 0 t R ≤ BMS.Order.globalZeroNorm n L 0 0 t u.R +
      ENNReal.ofReal ‖z‖ * BMS.Order.globalZeroNorm n L 0 0 t S := by
  intro R S
  have he (X) (φ : BMS.Field σ hσ X) : R X φ = u.R X φ + z * (v.R X φ - u.R X φ) := rfl
  have hS (X) (hx : IsPoly L 0 X) : Reg n (S X) := (hr' X hx).sub (hr X hx)
  have hm (X) (hx : IsPoly L 0 X) : Reg n (fun φ => z * S X φ) := (Reg.const z).mul (hS X hx)
  have hj {r : ℝ} (hp : 0 < r) (X) (hx : IsPoly L 0 X) (φ : BMS.Field σ hσ X) :
      BMS.Order.fieldJet n r (R X) φ ≤ BMS.Order.fieldJet n r (u.R X) φ +
        ENNReal.ofReal ‖z‖ * BMS.Order.fieldJet n r (S X) φ := by
    refine (BMS.Order.jet_pm (h := r) (hr X hx).smooth (hm X hx).smooth φ).1.trans
      (add_le_add le_rfl ?_)
    exact (BMS.Order.Fluct.jet_mul hp.le (contDiff_const (c := z)) (hS X hx).smooth φ).trans
      (mul_le_mul_of_nonneg_right (BMS.Order.Fluct.jet_const n φ r z) zero_le)
  refine ⟨?_, ?_, fun X hx => (hr X hx).add (hm X hx), ?_, ?_⟩
  · intro X hx φ
    simp only [he, hs X hx, hs' X hx, sub_self, mul_zero, add_zero]
  · constructor
    · intro X hx φ
      rw [he, he, hu.even X hx, hv.even X hx]
    · intro X hx a φ ψ ha
      rw [he, he, hu.translation X hx a φ ψ ha, hv.translation X hx a φ ψ ha]
    · intro X hx i φ ψ hi
      rw [he, he, hu.reflection X hx i φ ψ hi, hv.reflection X hx i φ ψ hi]
  · unfold BMS.Order.globalFieldNorm
    rw [← polymerNorm_mul]
    refine le_trans ?_ (polymerNorm_add_le ..)
    refine polymerNorm_mono_poly fun X hx => iSup_le fun φ => ?_
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right (hj hh X hx φ) zero_le).trans ?_
    rw [add_mul, mul_assoc (ENNReal.ofReal ‖z‖), ← div_eq_mul_inv, ← div_eq_mul_inv]
    have hle (f : BMS.Field σ hσ X → ℂ) :
        BMS.Order.fieldJet n h f φ / ENNReal.ofReal (largeReg κ φ) ≤ BMS.Order.fieldNorm n h κ f :=
      le_iSup (fun ψ => BMS.Order.fieldJet n h f ψ / ENNReal.ofReal (largeReg κ ψ)) φ
    exact add_le_add (hle _) (mul_le_mul_of_nonneg_left (hle _) zero_le)
  · unfold BMS.Order.globalZeroNorm
    rw [← polymerNorm_mul]
    refine le_trans ?_ (polymerNorm_add_le ..)
    exact polymerNorm_mono_poly fun X hx => hj ht X hx 0

end ConformalQFT.Lattice.Mesh
