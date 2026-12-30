import ConformalQFT.BridgeEndShort

/-! At the original lattice weight, supports too large to lift pay
two powers of the reference coupling from the stronger uniform bound.
At zero field this uses the smaller derivative radius. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Supported JetBd jetCost RootBound latticeBase Room bulkConstant
  hCost zeroCost rep)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option Elab.async false
attribute [local instance high] endEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
    {a : ℕ} [NeZero a] (ha : 29 ≤ a) (h : A.S.rg.size y ≤ 1) {K : Activities a}

namespace End

lemma jet_finite (hk : Uniform A K) (X : Finset (Volume.Site a)) :
    hCost A.S.rg.h P.κ X (K X) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hk.2.2.2.1 X).cost

lemma zero_finite (room : Room A) (hk : Uniform A K) (X : Finset (Volume.Site a)) :
    zeroCost A.S.rg.t X (K X) ≠ ⊤ :=
  ne_top_of_le_ne_top (jet_finite A hk X) (Volume.zeroCost_le room.radii X _ _)

include ha h in
lemma center_roots (room : Room A) (hk : Uniform A K) (he : Aligned A y J.D.cov.C K) :
    let d := D.center P.L ε
    RootBound ((P.L:ℝ)^5) (jetCost A.S.rg.h P.κ K) (Volume.coeff P * d^(1/2:ℝ)) ∧
    RootBound ((P.L:ℝ)^5) (fun X => (zeroCost A.S.rg.t X (K X)).toReal)
      (Volume.coeff P * d^2) := by
  intro d
  let B := (P.L:ℝ)^5
  let w := jetCost A.S.rg.h P.κ K
  let u := fun X => (zeroCost A.S.rg.t X (K X)).toReal
  have hB : 0 ≤ B := by unfold B; positivity
  have hd : 0 < d := A.S.pos
  have hl : d ≤ 1 := A.S.range.2.trans room.small
  have h₁ : B ≤ latticeBase d := (le_mul_of_one_le_left hB one_le_two).trans room.weight
  have hg := P.Ap
  have hh := P.Cp
  have hq : d^2 ≤ d^(1/2:ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hd hl (by norm_num)
  have hr : d^(3/4-ηB) ≤ d^(1/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hl (by norm_num [ηB])
  have hz : d^(11/4-ηB) ≤ d^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hd hl (by norm_num [ηB])
  have hb : RootBound (latticeBase d) w (1/54) := hk.2.2.2.2
  have hs : Supported u := by
    intro X hx
    simp only [u,hk.2.1 X hx,Volume.zero_cost_zero,ENNReal.toReal_zero]
  have hle (X) : u X ≤ w X :=
    ENNReal.toReal_mono (jet_finite A hk X) (Volume.zeroCost_le room.radii _ _ _)
  constructor
  · have hu := Volume.combine_roots ha hd hB h₁ hb hb.nonneg
      (Volume.jetCost_supported hk.2.1 _ _) (fun _ => le_rfl)
      (b := P.CL*d^(1/2:ℝ)+P.A*d^(3/4-ηB)) (fun i => by
        refine Volume.weighted_real (L := P.L) (u := fun X => hCost A.S.rg.h P.κ X (K X))
          (by positivity) ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        exact (short_jets A J y h room.small he (rep i)).1)
    refine hu.replace hB hu.nonneg (fun _ => le_rfl) ?_
    rw [Volume.coeff,add_mul,add_mul]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hg.le))
      (mul_le_mul_of_nonneg_left hq (pow_nonneg hB _))
  have hu := Volume.combine_roots ha hd hB h₁ hb (fun _ => ENNReal.toReal_nonneg) hs hle
    (b := P.CL*d^2+P.A*d^(11/4-ηB)) (fun i => by
      refine Volume.weighted_real (L := P.L) (u := fun X => zeroCost A.S.rg.t X (K X))
        (by positivity) ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (short_jets A J y h room.small he (rep i)).2)
  refine hu.replace hB hu.nonneg (fun _ => le_rfl) ?_
  rw [Volume.coeff,add_mul,add_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hg.le)) le_rfl

end End

include ha h in
theorem roots (room : Room A) (hk : Uniform A K) (he : Aligned A y J.D.cov.C K) :
    RootBound ((P.L:ℝ)^5) (jetCost A.S.rg.h P.κ K) (bulkConstant P * ε^(1/2:ℝ)) ∧
    RootBound ((P.L:ℝ)^5) (fun X => (zeroCost A.S.rg.t X (K X)).toReal)
      (bulkConstant P * ε^2) := by
  obtain ⟨hu,hv⟩ := End.center_roots A J y ha h room hk he
  have hC : 0 ≤ Volume.coeff P := by
    have := P.Ap
    have := P.Cp
    unfold Volume.coeff
    positivity
  have hp := A.S.small.range.1
  have hh := P.Ap
  have hd := A.S.range.2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one : P.A ≤ 1 + P.A) hp.le)
  constructor
  · refine hu.replace (by positivity) hu.nonneg (fun _ => le_rfl) ?_
    rw [bulkConstant,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow A.S.pos.le hd (by norm_num :
      (0:ℝ) ≤ 1/2)).trans ?_) hC
    rw [Real.mul_rpow (by positivity) hp.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine hv.replace (by positivity) hv.nonneg (fun _ => le_rfl) ?_
  rw [bulkConstant,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.S.pos.le hd _) hC

end
end ConformalQFT.Lattice.Bridge
