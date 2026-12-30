import ConformalPhi4.WardMobileValues

/-! Uniform terminal and touching bounds for the translated trajectory. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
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
variable {F} {q : Track F n odd} (hq : q.Fits b)
  (V : MobileSource A g m C B U M T K n r x f)
variable (S : MobileSetup F U R M T K r x f)
namespace MobileSource

include S in
theorem marked (i : ℕ) :
    RealData (V.w i) ∧
    (∃ u : Family A, values u = V.w i ∧
      Volume.Input A (2*P.κ) (mobileRegion P.L x r i) u) ∧
    ∃ y ∈ mobileRegion P.L x r i, ∃ z : RealAt A y,
      (∀ Y, z.val.val Y 0 = V.w i Y 0) ∧ Anchored.size z.val ≤ V.e i := by
  by_cases hi : i < mobileDepth r
  · obtain ⟨_,_,he,_,hw,_⟩ := V.early i hi
    rw [hw,he]
    obtain ⟨hz,⟨u,hu,h₁⟩,h₂⟩ := mobile_early F.critical F.units S.ctx.ready S.test S.radius
      S.mass_le n hi.le
    have hκ : (if i = 0 then 2*P.κ else P.κ) = P.κ ∨
        (if i = 0 then 2*P.κ else P.κ) = 2*P.κ := by split <;> simp
    have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
    have h₀ := F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
    have hi' := h₁.2.1
    rw [hu] at hi'
    have ha : 0 ≤ mobilePrefix D U M T r := by
      have := start_pos D P M r; unfold mobilePrefix; positivity
    have hx := (mobile_region P x r i).2.1
    exact ⟨hz,⟨u,hu,h₁.double hκ⟩,_,hx,terminal_lift hi' hx hz ha ((star_le_large A h₀ _ _).trans h₂)⟩
  obtain ⟨y,hy,_,u,hw,hu,_,_,_,he⟩ := V.tail i (le_of_not_gt hi)
  have h : values (A.representative u.val) = u.val.val := rep_eq u.val
  have hb : Volume.Input A P.κ (mobileRegion P.L x r i) (A.representative u.val) := by
    rw [Volume.Input,h]
    exact ⟨(mobile_region P x r i).1,hu,(Anchored.spec u.val).field,(Anchored.spec u.val).star⟩
  rw [hw,he]
  have hh : Anchored.flip u.val ∈ A.realSpace y := fun X φ => u.property X (-φ)
  have hr : Anchored.even u.val ∈ A.realSpace y := by
    rw [Anchored.even_apply]
    exact (A.realSpace _).smul_mem _ ((A.realSpace _).add_mem u.property hh)
  refine ⟨u.property,⟨_,h,hb.double (.inl rfl)⟩,y,hy,⟨_,hr⟩,fun Y => ?_,le_rfl⟩
  change (Anchored.even u.val).val Y 0 = _
  rw [NoiseMap.even_value,neg_zero]; ring

include S in
theorem absent (q : Track F n odd) (l i : ℕ) (hi : ¬sep P.L r x i) :
    V.pair q l i = 0 := by
  obtain ⟨z,hz,ht⟩ := not_not.mp hi
  obtain ⟨_,⟨u,hu,h₁⟩,_⟩ := V.marked S i
  have h := S.ctx.links.early.touch (n+i) (l-i) _ _ (S.located i) u h₁ z hz Δ₀ rfl ht
    (q.v i).val
  rw [hu] at h
  rw [pair,mobilePair,h,Complex.zero_re]

include S hq in
theorem connected (l : ℕ) :
    |V.pair q l l - V.src l l * vacuum q l l| ≤
      K * b l * Abstract.reach P.L ‖x‖ l * V.e l := by
  have h := mobile_distance P x r l
  obtain ⟨_,_,y,hy,z,hz,hb⟩ := V.marked S l
  have hd := h.imp_right (fun h => show BlockGap {y} {Δ₀} _ from
    fun u hu => h u (singleton_subset_iff.mpr hy hu))
  have hc := endpoint_cost F.critical S.ctx.endSmall S.ctx.links.limits
    ((mobile_region P x r l).1.2 _ hy) rfl F.small (n+l) hd z (q.v l)
  rw [pair,src,vacuum,Nat.sub_self]
  simp only [endpointPair,readReal,terminal,terminalSum,hz] at hc
  change |(endpointPair A g m (n+l) (V.w l) (q.v l).val.val).re -
    (terminal A g m (n+l) (V.w l)).re * readReal g m (n+l) (q.v l)| ≤ _
  refine hc.trans ?_
  have hp := reach_bound P.odd.pos (2*(blocks r).card) l x l (Nat.le_succ _)
  have hh : 0 ≤ Abstract.reach P.L ‖x‖ l := by unfold Abstract.reach; positivity
  have h₀ := (hq l).1.1
  have he' := V.source.even_nonneg l
  calc
    _ ≤ 4 * (reachPrice (2*(blocks r).card)*Abstract.reach P.L ‖x‖ l) * V.e l * b l := by
      have hv := (hq l).1.size_le
      have := apply_nonneg Anchored.size (q.v l).val
      have := apply_nonneg Anchored.size z.val
      have hr' : 0 < reachPrice (2*(blocks r).card) := by unfold reachPrice; positivity
      gcongr
    _ = 4 * reachPrice (2*(blocks r).card) * b l * Abstract.reach P.L ‖x‖ l * V.e l := by ring
    _ ≤ _ := by have := S.last; gcongr

end MobileSource
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
