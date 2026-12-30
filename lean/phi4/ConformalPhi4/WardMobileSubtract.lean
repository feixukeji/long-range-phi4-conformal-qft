import ConformalPhi4.WardMobileProjection

/-! Sum of the individual intersection restrictions. A unit with
nonzero coefficient always covers the entire new source. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk} (hy : y.lev = 0)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (hj : Located X j) {a : ℝ}
variable (H : MobileLaws A g m) {p : E3 → ℝ} (hp : Located (nextRegion P.L X) p)
  (W : MobileStep A g m C B k y X j (sourceBound U.src T))
  (w : RealAt A y) (hw : AtMark A 0 X w.val.val)
namespace MobileStep

private lemma pair_sum {V Z : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    (L : V →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (R : Z →ₗ[ℝ] ℝ) (v : Z)
    (S : Finset (Finset Blk)) (d : Finset Blk → ℝ)
    (u : Finset Blk → V) (t : Finset Blk → Z) (z : ℝ)
    (he : ∀ Y ∈ S, d Y ≠ 0 → L (u Y) v + R (t Y) = z) :
    L (∑ Y ∈ S, d Y • u Y) v + R (∑ Y ∈ S, d Y • t Y) = (∑ Y ∈ S, d Y) * z := by
  rw [map_sum,LinearMap.sum_apply,map_sum,← sum_add_distrib,sum_mul]
  refine sum_congr rfl fun Y hY => ?_
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_add]
  by_cases h : d Y = 0
  · rw [h,zero_mul,zero_mul]
  rw [he Y hY h]

include G H hX hx hw hp in
theorem removed_pair (l : ℕ) (v t : A.RealV) (hv : Spare v.val a)
    (he : t.val.val = collectedSum A g m k w.val v.val.val)
    (L : RealAt A (parentMark P.L y) →ₗ[ℝ] A.RealV →ₗ[ℝ] ℝ)
    (hL : ∀ z u, L z u = mobilePair A g m (k+1) l p z.val.val u.val.val)
    (R : A.RealV →ₗ[ℝ] ℝ) (hR : ∀ u, R u = finalValue A g m (k+1) l p u.val.val) :
    L (W.removed w) v + R t =
      W.scalar w.val * mobileSingle A g m (k+1) l p (nextRegion P.L X) v.val.val := by
  have h (Y : Finset Blk) (hY : Y ∈ Flow.sm P.L y) :
      ∃ u : A.RealV, u.val.val = contact A g m (k+1) (nextRegion P.L Y) v.val.val := by
    have h₁ := next_poly (small_legal (P := P) (hX.2 _ hx) hY).1
    obtain ⟨u,hu,_⟩ := collect_spare F.critical rfl h₁ F.small F.units (Or.inl rfl)
      v hv hv.even (mem_union_right _ (mem_singleton_self Δ₀)) (k+1)
    exact ⟨u,hu⟩
  choose! u hu using h
  have ht : t = ∑ Y ∈ Flow.sm P.L y, W.coeff w.val Y • u Y := by
    apply Subtype.ext
    apply Subtype.ext
    simp only [he,collectedSum,Submodule.coe_sum,Submodule.coe_smul_of_tower,coeff]
    exact sum_congr rfl fun Y hY => by rw [hu Y hY]
  rw [ht]
  refine pair_sum (V := RealAt A (parentMark P.L y)) (Z := A.RealV) L R v
    (Flow.sm P.L y) (W.coeff w.val) W.unitAt u _ (fun Y hY h₀ => ?_)
  obtain ⟨h₁,h₂⟩ := W.coeff_site hX hx hp w hw hY h₀
  rw [hL,hR,W.unitAt_val hY,hu Y hY]
  exact H.single _ _ _ _ _ h₁ (next_poly hX) h₂ hp v

include G H hX hx hw hj in
theorem denominator (ht : mass j ≤ T) (c : ℝ) (l : ℕ) :
    let p := nextSource P.L (scalingDimension ε) j
    c * mobileZ A g m k (l+1) j X + finalValue A g m k (l+1) j w.val.val =
      (c+W.scalar w.val)*mobileZ A g m (k+1) l p (nextRegion P.L X) +
      finalValue A g m (k+1) l p (W.update c w.val).val := by
  intro p
  have hp : Located (nextRegion P.L X) p := located_next hj P.odd _
  obtain ⟨R,_,hR,_⟩ := G.mobile_forms (y := parentMark P.L y) rfl hp.1 (next_bound A ht) (k+1) l
  have h₁ (u : RealAt A y) :
      R (W.Q.action F W.E u) = finalValue A g m k (l+1) j u.val.val := by
    rw [hR,W.Q.action_eq,finalValue,finalValue,propagate_first,
      show k+(l+1) = k+1+l by omega]
    rfl
  have h₂ : R (other F.critical W.E rfl W.u) = mobileZ A g m (k+1) l p (nextRegion P.L X) := by
    rw [hR,other_formula,W.exact_unit]
    exact H.preserve _ _ _ _ hX hp
  have h₃ := W.unit_value hX hx H hp w hw l R hR
  have h₄ := congrArg R (W.projected F w c)
  simp only [map_add,map_smul,smul_eq_mul,h₁,h₂,h₃,hR (W.output F c w),W.exact_unit] at h₄
  change _ = _ + finalValue A g m (k+1) l p (W.output F c w).val.val
  rw [mobileZ]
  linarith only [h₄]

end MobileStep
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
