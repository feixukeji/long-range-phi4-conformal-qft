import ConformalPhi4.WardOperatorFamily
import ConformalPhi4.WardCollapse

/-! Unit estimates uniform in the bare coupling, depth, and position. -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling Ins Extraction Classical
set_option maxHeartbeats 1000000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {k : ℕ} {B : Finset Blk}

def unitField (P : Plan N) (ε : ℝ) := ((P.CL + P.A) * P.A^(1/2:ℝ)) * ε^(1/2:ℝ)
def unitStar (P : Plan N) (ε : ℝ) := ((P.CL + P.A) * P.A^2) * ε^2
def unitCost (P : Plan N) (B : Finset Blk) (a : ℝ) :=
  polymerWeight P.L 0 B * ENNReal.ofReal (2^8 * (432*a))

def UnitsSmall (P : Plan N) (ε : ℝ) : Prop :=
  216 * unitField P ε ≤ 1 ∧ 216 * unitStar P ε ≤ 1

theorem units_small (P : Plan N) : ∀ᶠ ε in 𝓝[>] 0, UnitsSmall P ε := by
  have hf : Continuous (fun x => 216 * unitField P x) := by
    unfold unitField; fun_prop (disch := norm_num)
  have ht : Continuous (fun x => 216 * unitStar P x) := by unfold unitStar; fun_prop
  exact eventually_nhdsWithin_of_eventually_nhds
    (((hf.tendsto 0).eventually_le_const (by norm_num [unitField,Real.zero_rpow] : 216*unitField P 0 < 1)).and
     ((ht.tendsto 0).eventually_le_const (by norm_num [unitStar] : 216*unitStar P 0 < 1)))

namespace Dynamics

def physicalWeight (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (l : Blk)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ {l}) :=
  Complex.exp (-potential Set.univ (A.input g m k).g (A.input g m k).m ((A.J.D.C : E3 → ℝ) 0) φ)

namespace Critical
variable (H : A.Critical g m) (he : P.A*ε ≤ 1)
include H he

theorem physical_good (k : ℕ) (hb : IsPoly P.L 0 B) :
    BMS.Unit.Good B A.S.rg.h A.S.rg.t (A.physicalWeight g m k) := by
  intro l hl
  have hu : ∀ x ∈ ({l} : Finset Blk), x.lev = 0 := by simpa using hb.2 l hl
  have hv := (A.local_est.stability _ _ hu (blockRegion {l}) (region_meas _) (Set.Subset.refl _)
    _ _ (H.couplings he k)).1
  rw [potential_full] at hv
  refine ⟨((A.trace_bound hu).potential_regular MeasurableSet.univ _ _ _).neg.exp,fun φ => ?_⟩
  have hq : 0 ≤ quarticOn (blockRegion {l}) φ :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hn := A.S.pos
  have ht := (stableJet hv φ).trans (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq))))
  have hs := (hv φ).2.trans (pow_le_pow_right₀ (by norm_num)
    (Finset.card_filter_le _ _))
  refine ⟨?_,?_⟩
  · simp only [Finset.card_singleton,pow_one,ENNReal.ofReal_ofNat] at ht
    exact ht
  · simp only [Finset.card_singleton,pow_one] at hs
    exact hs

theorem unit_rates (k : ℕ) :
    globalFieldNorm P.L 0 0 A.S.rg.h P.κ (A.bulkInput g m k) ≤ ENNReal.ofReal (unitField P ε) ∧
    globalZeroNorm P.L 0 0 A.S.rg.t (A.bulkInput g m k) ≤ ENNReal.ofReal (unitStar P ε) := by
  have hp := P.Ap
  have hc := P.Cp
  have hx := A.S.pos
  have hx' := A.S.range.2.trans he
  have hε := A.S.small.range.1
  obtain ⟨hf,hz⟩ := H.input_bounds he k
  constructor
  · refine hf.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),unitField,mul_assoc,
      ← Real.mul_rpow hp.le hε.le,add_mul]
    have hu := Real.rpow_le_rpow hx.le A.S.range.2 (by norm_num : (0:ℝ) ≤ 1/2)
    exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left hu hc.le)
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_ge hx hx'
        (by norm_num [ηB] : (1/2:ℝ) ≤ 3/4-ηB)).trans hu) hp.le))
  · refine hz.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),unitStar,mul_assoc,← mul_pow,add_mul]
    have hu := pow_le_pow_left₀ hx.le A.S.range.2 2
    have hs : D.center P.L ε ^ (11/4-ηB) ≤ D.center P.L ε ^ 2 := by
      rw [← Real.rpow_natCast _ 2]
      exact Real.rpow_le_rpow_of_exponent_ge hx hx' (by norm_num [ηB])
    exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left hu hc.le)
      (mul_le_mul_of_nonneg_left (hs.trans hu) hp.le))

theorem unit_estimate (hu : UnitsSmall P ε) (hb : IsPoly P.L 0 B) (h8 : B.card ≤ 8)
    {y : Blk} (hy : y ∈ B) {K : Family A} (hK : (fun X => (K X).toFun) = A.bulkInput g m k) :
    let v := A.physicalWeight g m k
    ∃ u u₀ : A.V y, u.val = BMS.Unit.mark P.L v K B ∧ u₀.val = BMS.Unit.pureWeight v B ∧
      ENNReal.ofReal (Anchored.size (u-u₀)) ≤ unitCost P B (unitField P ε) ∧
      ENNReal.ofReal (Anchored.starNorm (u-u₀)) ≤ unitCost P B (unitStar P ε) ∧
      ∀ Λ, B ⊆ Λ → ∀ φ : BMS.Field A.S.rg.σ A.S.rg.hσ Λ,
        insertOne (Tch P.L) Λ (BMS.Unit.cell v φ) (fun Y => readSub K Y φ)
          (BMS.Unit.eval u.val φ) = gasOn (Tch P.L) Λ (BMS.Unit.cell v φ) (fun Y => readSub K Y φ) := by
  intro v
  have hv := H.physical_good he k hb
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  obtain ⟨hf,hz⟩ := H.unit_rates he k
  rw [← hK] at hf hz
  have hp := P.Ap
  have hc := P.Cp
  have hε := A.S.small.range.1
  have ha : 0 ≤ unitField P ε := by unfold unitField; positivity
  have hd : 0 ≤ unitStar P ε := by unfold unitStar; positivity
  have ht : 0 ≤ A.S.rg.t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let u₀ : A.V y := ⟨_,hv.pure_anchored hb hy A.radius_pos.le ht P.κp.le⟩
  let r : A.V y := ⟨_,hv.correction_anchored P.odd hb h8 hy A.radius_pos.le ht P.κp.le
      hs ha hd hu.1 hu.2 hf hz⟩
  refine ⟨u₀+r,u₀,rfl,rfl,?_,?_,fun _ h φ => BMS.Unit.insert_mark P.odd h φ⟩
  · rw [add_sub_cancel_left,Anchored.size_eq]
    exact hv.correction_cost P.odd hb h8 hs A.radius_pos.le (.inl rfl) (q := some P.κ)
      (by simpa using P.κp.le) ha hu.1 hf
  · rw [add_sub_cancel_left,Anchored.star_eq]
    exact hv.correction_cost P.odd hb h8 hs ht (.inr rfl) (q := none) (by simp) hd hu.2 hz

end Critical
end Dynamics
end
end ConformalPhi4.Flow.FC.DCutoff
