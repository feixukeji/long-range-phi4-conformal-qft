import ConformalPhi4.WardSourceMap

/-! The extra epsilon for the canonical unit includes the polymers
meeting the marked block, at every depth of the autonomous trajectory. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg
variable {S : SourcePlan P} (R : S.Ready D ε) (H : A.Critical g m)
  (T : StepLine A.J.M P.odd (A.input g m n) K k y)
  (hK : values K = A.bulkInput g m n)
  (hk : Input A (2*P.κ) B k) (hy : y ∈ B)
open BMS.Projection FSp
variable (hy₀ : y.lev = 0) {r : Sm → ℝ} {b : ℝ} (hr : Noise A.J.M.P r b)
local notation "par" => parentMark P.L y

theorem combined_eq (v : A.V y) :
    ENNReal.ofReal (A.combined v) = mixed A 0 P.κ v.val := by
  rw [combined,ENNReal.ofReal_max,ENNReal.ofReal_mul (sq_nonneg _),Anchored.size_eq,Anchored.star_eq]
  rfl

theorem transferred {x : Blk} {w : A.V x} {f : Data A} (he : w.val = toFineLayer P.L f) :
    ENNReal.ofReal (Anchored.size w) = large A 1 0 P.κ f ∧
    ENNReal.ofReal (A.combined w) = mixed A 1 P.κ f := by
  have h := (Anchored.spec w).regular
  rw [he] at h
  have hs := rename_smooth P.odd h
  rw [Anchored.size_eq,combined_eq,he,rename_apply]
  unfold mixed star large
  rw [relabelRemainder_globalFieldNorm P.odd.pos _ _ _ hs,
      relabelRemainder_globalZeroNorm P.odd.pos _ _ hs]
  exact ⟨rfl,rfl⟩

namespace NoiseMap
variable (F : NoiseMap A g m n y r)

include R H hy₀ hr in
theorem bounds (v : A.V y) :
    Anchored.size (F.map v) ≤ S.bothPrice * b * Anchored.size v ∧
    A.combined (F.map v) ≤ S.bothPrice * b * A.combined v := by
  have h := (R.costs H (F.line v) F.background (source_input hy₀ v)
    (mem_singleton_self _) hr).weaken (Or.inl rfl) le_rfl
  have hv : values (A.representative v) = v.val := rep_eq v
  rw [hv] at h
  obtain ⟨h₁,h₂⟩ := transferred (F.formula v)
  have hp := mul_nonneg S.both_pos.le hr.nn
  constructor
  · apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp (apply_nonneg _ _))).mp
    rw [h₁,ENNReal.ofReal_mul hp,Anchored.size_eq]
    exact h.1
  · apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp (combined_nn v))).mp
    rw [h₂,ENNReal.ofReal_mul hp,combined_eq]
    exact h.2

variable (hs : S.Small ε) (hmean : ∫ ζ, (r ζ:ℂ) ∂A.J.M.P = 0)

include R H hy₀ hr hs hmean in
lemma pure_bound {v : A.V y} (hv : v.val = A.Pure y (A.physicalWeight g m n)) :
    A.combined (F.map v) ≤ S.purePrice*b*ε := by
  have h := SourcePlan.pure_mix R H (F.line v) F.background (source_input hy₀ v)
    (mem_singleton_self _) hs hy₀ ((rep_eq v).trans hv) hr hmean
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg S.pure_pos.le hr.nn)
    A.S.small.range.1.le)).mp
  rw [(transferred (F.formula v)).2]
  exact h

def unitPrice (S : SourcePlan P) := S.purePrice + S.bothPrice * settlePrice P

lemma unit_pos (S : SourcePlan P) : 0 < unitPrice S :=
  add_pos S.pure_pos (mul_pos S.both_pos (settle_pos P))

include R H hr hs hmean in
theorem centered (F : NoiseMap A g m n Δ₀ r) (hsmall : UnitsSmall P ε)
    {u : A.V Δ₀} (hu : A.IsUnit g m n u) :
    A.combined (F.map u) ≤ unitPrice S * ε * b := by
  obtain ⟨K,hK,he⟩ := hu
  obtain ⟨u',v,hu',hv,hf,ht,_⟩ := H.unit_estimate R.small hsmall
    (Wick.single_poly P.L (y := Δ₀) rfl) (by simp) (mem_singleton_self _) hK
  have he' : u' = u := Subtype.ext (hu'.trans he.symm)
  subst u'
  have hp := mul_nonneg S.both_pos.le hr.nn
  have h₁ := F.pure_bound R H rfl hr hs hmean hv
  have h₂ := (F.bounds R H rfl hr (u-v)).2.trans (mul_le_mul_of_nonneg_left
    (settle_cost hsmall hf ht) hp)
  have h := combined_add (F.map v) (F.map (u-v))
  rw [← map_add,add_sub_cancel] at h
  exact h.trans ((add_le_add h₁ h₂).trans_eq (by unfold unitPrice; ring))

end NoiseMap
end
end ConformalPhi4.Volume
