import ConformalPhi4.WardBulkPairData

/-! The initial physical velocity in the scaled tangent space.
The second entry of the unscaled velocity is minus the quadratic
coefficient of the dilation defect. -/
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
variable {X : Finset Blk} (hX : IsPoly P.L 0 X)
  (H : A.Critical g m) (he : ModeReady P ε)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

def initialCost (A : D.Dynamics P ε) (g m : ℝ) :=
  ENNReal.ofReal (growth P.c P.G 6) * 2^2 *
    (pairCost (D.supD []) g m (Frame.variance₀ A) A.S.rg.h * 4)

lemma initialCost_fin (A : D.Dynamics P ε) (g m : ℝ) : initialCost A g m ≠ ⊤ :=
  ENNReal.mul_ne_top (by finiteness)
    (ENNReal.mul_ne_top (pairCost_fin _ _ _ _ _) (by finiteness))

include hX H he in
lemma initialPair_cost (hc : X.card ≤ 2) :
    Regular (initialPair A g m X) ∧
    fieldNorm A.S.rg.h P.κ (initialPair A g m X) ≤ initialCost A g m := by
  have hb : Continuous (halfShell D) := (sm_cont D.shell).div_const _
  obtain ⟨hr,hq⟩ := pair_bound (A.trace_bound hX.2) hb hX.2 A.radius_pos
    (Wick.shell_bound D) hc g m (Frame.variance₀ A)
  have hv : Regular (potentialAt A g m 0 X) :=
    (A.trace_bound hX.2).potential_regular MeasurableSet.univ _ _ _
  have hs := (A.local_est.stability X 0 hX.2 (blockRegion X) (region_meas _)
    (Set.Subset.refl _) _ _ (H.couplings he.1.1 0)).1
  rw [potential_full] at hs
  have hz : initialPair A g m X = fun φ =>
      pairAverage (halfShell D) g m (Frame.variance₀ A) φ * Complex.exp (-potentialAt A g m 0 X φ) :=
    funext fun _ => if_pos hX
  rw [hz]
  refine ⟨hr.mul hv.neg.exp,?_⟩
  have h := fieldNorm_le_of_jet (power_stable_reg A.local_est P.κp.le A.S.pos hX
    (by omega) P.cp (by norm_num : 6 ≤ 9) hr hv hs hq)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hc) zero_le) zero_le)

include H he in
theorem initialPair_class :
    RemainderClass P.L 0 A.S.rg.h P.κ A.S.rg.t (initialPair A g m) := by
  have hf : Volume.large A 0 0 P.κ (initialPair A g m) ≠ ⊤ := by
    let b := ENNReal.ofReal (((P.L:ℝ)^5)^2) * initialCost A g m
    have hb : (2:ℝ≥0∞)^(9^3:ℕ) * b ≠ ⊤ := ENNReal.mul_ne_top (by finiteness)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (initialCost_fin A g m))
    refine ne_top_of_le_ne_top hb (pairs_cost P.odd.pos
      (a := fun Y => fieldNorm A.S.rg.h P.κ (initialPair A g m Y)) (b := b) ?_ ?_)
    · intro Y hY hc
      refine mul_le_mul ?_ (initialPair_cost hY H he hc).2 zero_le zero_le
      rw [Fill.weight_base,Fill.base,Real.rpow_zero,one_mul]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (one_le_pow₀ P.L1.le) hc)
    intro Y hy
    simp [initialPair_off A g m hy,fieldNorm]
  refine ⟨fun Y hn φ => if_neg hn,initialPair_symmetry A g m,?_,
    fun Y φ => Complex.conj_eq_iff_im.mp (initialPair_real A g m Y φ),hf,
    ne_top_of_le_ne_top hf ((le_max_left _ _).trans (PairPlan.mixed_le he _))⟩
  intro Y hy
  rcases le_or_gt Y.card 2 with hc|hc
  · exact (initialPair_cost hy H he hc).1
  rw [initialPair_off A g m hc]
  exact Regular.const _

def initialR (H : A.Critical g m) (he : ModeReady P ε) : A.S.rg.Rem :=
  ⟨initialPair A g m,initialPair_class H he⟩

def initialTangent (H : A.Critical g m) (he : ModeReady P ε) : A.Tangent :=
  ((-Frame.defectTwo ε m)/A.S.rg.b, ε*g/A.S.rg.a, A.S.rg.r⁻¹ • initialR H he)

theorem initial_physical (H : A.Critical g m) (he : ModeReady P ε) :
    A.S.rg.physical (initialTangent H he) =
      (ε*g, ((3+ε)/2)*m,initialR H he,0) := by
  simp only [RG.physical,LinearMap.coe_mk,AddHom.coe_mk,initialTangent]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact mul_div_cancel₀ _ A.S.rg.ap.ne'
  · change A.S.rg.b * (-Frame.defectTwo ε m / A.S.rg.b) = _
    rw [mul_div_cancel₀ _ A.S.rg.bp.ne',Frame.defectTwo,scalingDimension]; ring
  exact smul_inv_smul₀ A.S.rg.rp.ne' (initialR H he)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
