import ConformalQFT.BridgePassQ
import ConformalQFT.BridgeAgree
import ConformalPhi4.UV.Bulk.Stability

/-! Uniform translated bounds on the unit box. The singleton bound
uses B3 at the singleton's own level; off polymers the bulk vanishes. -/
namespace ConformalQFT.Lattice.Bridge.Pass
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh (Patch restrict)
open Mesh.Quotient.Ordinary (Factors ShiftBound Moves weight weight_one)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option Elab.async false
attribute [local irreducible] BMS.potential localQ

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε α : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell)

lemma background_bound (he : P.A * ε ≤ 1) (X : Finset Blk) :
    ∃ C ≥ (0:ℝ), ∀ y, A.S.rg.size y ≤ 1 → ∀ φ : Patch X,
      ‖End.background A J y X φ‖ ≤ C * largeReg P.κ φ := by
  let d := D.center P.L ε
  have hd : 0 < d := A.S.pos
  have := P.Ap
  have := P.Cp
  let C := P.CL * d^(1/2:ℝ) + P.A * d^(3/4-ηB)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,fun y hy φ => ?_⟩
  by_cases hx : IsPoly P.L 0 X
  · have hh := (End.bounds A J y hy he).1
    refine Limit.value_bound (End.regular A J y X) hC
      ((le_polymerNorm P.odd.pos le_rfl hx (fun Y => fieldNorm A.S.rg.h P.κ
        (End.background A J y Y))).trans (hh.trans_eq ?_)) φ
    unfold C d
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  have hz : End.background A J y X φ = 0 := stepInputK_supported (u := A.S.rg.input y)
    J.D.cov.C (A.S.rg.rem_class y.2.2.1).support X hx φ
  exact (congrArg norm hz).trans_le (by rw [norm_zero]; exact mul_nonneg hC (Real.exp_pos _).le)

lemma block_bound (he : P.A * ε ≤ 1) (y : A.S.rg.Point) (hy : A.S.rg.size y ≤ 1)
    (l : Blk) (φ : Sm) : ‖(layer A J y).V φ l‖ ≤ 2 := by
  let V := BMS.potential (X := {l}) (hσ := A.S.rg.hσ) Set.univ
    (A.S.rg.input y).g (A.S.rg.input y).m (J.D.cov.C 0)
  have hv : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (blockRegion {l}) V := by
    unfold V
    rw [← potential_full]
    exact ((End.estimate A J).stability {l} l.lev (by simp) (blockRegion {l}) (region_meas _)
      (Set.Subset.refl _) _ _ (End.couplings A y hy he)).1
  let u := restrict {l} φ
  have hq : 0 ≤ quarticOn (blockRegion {l}) u :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hd := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num : (0:ℝ) ≤ 4))) hq)
  refine (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    ((UV.Bulk.value_le _ _ _).trans ((stableJet hv u).trans (ENNReal.ofReal_le_ofReal ?_)))
  rw [Finset.card_singleton,pow_one]
  exact mul_le_of_le_one_right zero_le_two hd

variable {y : ℕ → A.S.rg.Point} {z : A.S.rg.Point}

lemma background_shift (he : P.A * ε ≤ 1) (ha : 0 < α) (hb : ∀ n, A.S.rg.size (y n) ≤ 1)
    (X : Finset Blk) : ShiftBound P.κ α X 1 (fun n => (layer A J (y n)).K X) := by
  intro r hr φ ψ hφ
  obtain ⟨C,hC,h⟩ := background_bound A J he X
  have hk := P.κp
  obtain ⟨M,hM,H⟩ := largeReg_locally_bounded (by positivity : 0 ≤ 2*P.κ) (restrict X ψ)
  refine ⟨C*M,by positivity,?_⟩
  filter_upwards [(hφ X).eventually H] with n hn
  have hu : Volume.OnBlocks X (fun ζ : Sm => φ n + ζ) :=
    fun _ _ x _ => measurable_const.add (Volume.eval_meas (DCutoff.euclid x))
  refine ⟨Volume.readable_regular (A := A) (End.regular A J (y (r n))) _ _ X hu,fun ζ => ?_⟩
  refine (h _ (hb (r n)) (restrict X (φ n + ζ))).trans ?_
  rw [mul_assoc,pow_one,restrict,map_add]
  have hw : largeReg (2*P.κ) (restrict X ζ) ≤ weight P.κ α X ζ := by
    rw [weight,fluctReg,largeReg,largeReg,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_nonneg hk.le (CubeSobolev.gradient_nn (restrict X ζ)),
      mul_nonneg ha.le (CubeSobolev.mass_nn (restrict X ζ))]
  exact mul_le_mul_of_nonneg_left ((largeReg_add_le hk.le _ _).trans
    (mul_le_mul hn hw (Real.exp_pos _).le hM)) hC

theorem factors (he : P.A * ε ≤ 1) (ha : 0 < α) (hb : ∀ n, A.S.rg.size (y n) ≤ 1)
    (hy : Tendsto (fun n => A.S.rg.size (y n-z)) atTop (𝓝 0)) :
    Factors P.κ α (fun n => layer A J (y n)) (layer A J z) := by
  have hv (c : ℝ) (l : Blk) : Moves (fun n φ => Complex.exp (-BMS.potential Set.univ
      (A.S.rg.input (y n)).g (A.S.rg.input (y n)).m c (restrict {l} φ)))
      (fun φ => Complex.exp (-BMS.potential Set.univ (A.S.rg.input z).g
        (A.S.rg.input z).m c (restrict {l} φ))) := by
    intro r hr φ ψ hφ
    exact (potential_limit A (i := l.lev) (X := {l}) (by simp) c
      (y := y ∘ r) (hy.comp hr) (hφ {l})).neg.cexp
  refine ⟨fun X => ⟨?_,background_shift A J he ha hb X⟩,
    fun l => ⟨hv (J.D.cov.C 0) l,?_⟩,fun l => hv _ l⟩
  · intro r hr φ ψ hφ
    exact background_limit A J he (y := y ∘ r) (fun n => hb _) (hy.comp hr) (hφ X)
  intro r hr φ ψ hφ
  refine ⟨2,zero_le_two,Eventually.of_forall fun n => ?_⟩
  have hu : Volume.OnBlocks {l} (fun ζ : Sm => φ n + ζ) :=
    fun _ _ x _ => measurable_const.add (Volume.eval_meas (DCutoff.euclid x))
  refine ⟨Agree.weight A (y (r n)) hu (Finset.mem_singleton_self _) (J.D.cov.C 0),fun ζ => ?_⟩
  rw [pow_one]
  exact (block_bound A J he _ (hb _) l _).trans
    (le_mul_of_one_le_right zero_le_two (weight_one P.κp ha _ _))

end
end ConformalQFT.Lattice.Bridge.Pass
