import ConformalQFT.BridgeEndReal
import ConformalQFT.BridgeEndShift
import ConformalQFT.BridgeEndProbe

/-!
# Periodic backgrounds and terminal measurements for changing shells (§4.6)

`small` and `roots` compare short supports with any aligned shell,
and `update_real` propagates reality through its periodic integration.
`terminal` and `measure_probe` read a background aligned with the
reference shell, with no assumption on its history.
-/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities reg TerminalRoom Direction reg_zero rootPrice_nn)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option Elab.async false
attribute [local instance high] endEq

theorem measure_probe {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε : ℝ} (A : D.Dynamics P ε) (y : A.S.rg.Point) {a : ℕ} [NeZero a]
    (ha : 29 ≤ a) (h : A.S.rg.size y ≤ 1) {K : Activities a}
    (room : TerminalRoom A) (hk : Uniform A K) (he : Aligned A y A.J.D.cov.C K)
    (U : DCutoff) (t : ℝ)
    (hr : ∀ X : Finset (Volume.Site a), reg P.κ X (UV.probeAt U t a) ≤ UV.probeReg U t P.κ) :
    let Z := gas A y (A.J.D.cov.C 0) K
    ‖Z (UV.probeAt U t a) / Z 0 / (Real.exp (probeChange A y U t) : ℂ) - 1‖ ≤
      UV.errorPrice U P t * ε^2 := by
  intro Z
  have hr' : 0 ≤ UV.probeReg U t P.κ := (Real.exp_pos _).le
  have hB : 1 ≤ UV.probeSize U t := le_max_left ..
  have ha' : 3 ≤ a := by omega
  have hx := End.shifted A A.J y ha h room.toRoom hk he hB hr' (UV.probe_dir ha' U t) hr 0
  have hz := End.shifted A A.J y ha h room.toRoom hk he le_rfl zero_le_one
    (Direction.zero zero_le_one _) (fun X => (reg_zero X P.κ).le) 0
  have hi : ‖(Real.exp (probeChange A y U t) : ℂ)⁻¹‖ ≤ Real.exp |UV.changePrice U P t| := by
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_neg]
    refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ((End.change_bound A y h U t).trans ?_))
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) A.small.pos.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (by linarith [A.S.small.range.2]))
  obtain ⟨hne,hratio⟩ := terminal A y ha h room hk he
  refine (Volume.gas_error (K' := fun X => K X (UV.probeAt U t a))
    hne (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (End.central_weight A y ha' U t)
    (fun _ => End.off_weight A y _ U t) (fun _ => End.off_kernel hk.1 U t) hratio).trans ?_
  rw [UV.errorPrice,add_mul,mul_assoc]
  exact add_le_add ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hi (mul_nonneg (rootPrice_nn P hB hr') (sq_nonneg _)))) hz

end
end ConformalQFT.Lattice.Bridge
