import ConformalPhi4.WardMobileRead

/-! The first few steps of a translated source at the enlarged
regulator. The collision is read at the point anchor. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hx : y ∈ X)
  (hj : Located X j) (ht : mass j ≤ T)
  {w : Family A} {a t δ : ℝ} (hw : Volume.Input A (2*P.κ) X w)
  (hr : RealData (values w)) (ha : 0 ≤ a)
  (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
  (v : A.RealV) (hv : Anchored.size v.val ≤ t)
  (hd : δ = 0 ∨ BlockGap (cover P.L X) (cover P.L {Δ₀}) δ)

include G hj ht hw hr ha hb in
theorem Context.advance_at (n : ℕ) (hx : y ∈ nextRegion P.L X) :
    ∃ u : RealAt A y, u.val.val = shellImage A g m n j (values w) ∧
      AtMark A 0 (nextRegion P.L X) u.val.val ∧ Spare u.val (stepPrice U T * a) := by
  let V := shellImage A g m n j (values w)
  have hm : RealData V := (oneMark_real F.critical hr n j).relabel
  obtain ⟨hv,hf,_⟩ := weighted_step F.critical G.ready hj ht n hw
  have hs : AtMark A 0 (nextRegion P.L X) V := relabel_support hv
  have ht' := step_pos U T
  have h₁ : Volume.large A 0 1 P.κ V ≤ ENNReal.ofReal (stepPrice U T * a) := by
    unfold V shellImage
    rw [rename_apply,ENNReal.ofReal_mul ht'.le]
    unfold Volume.large
    rw [relabelRemainder_globalFieldNorm P.odd.pos _ _ _ (fun X _ => (hv.2.2 X).fixed.smooth 0)]
    exact (polymerNorm_weight_mono (by norm_num : (1:ℝ) ≤ 11) _).trans
      (hf.trans (mul_le_mul_of_nonneg_left hb zero_le))
  have h₂ : Volume.large A 0 0 P.κ V ≤ ENNReal.ofReal (stepPrice U T * a) :=
    (polymerNorm_weight_mono (L := P.L) (i := 0) (by norm_num : (0:ℝ) ≤ 1)
      (fun X => fieldNorm A.S.rg.h P.κ (V X))).trans h₁
  have hn := mul_nonneg ht'.le ha
  obtain ⟨z,hz,_⟩ := real_vector hn hn hs hx hm h₂ ((PairPlan.mixed_le G.ready.mode V).trans h₂)
  exact ⟨z,hz,hz.symm ▸ hs,hn,by rw [hz]; exact h₁⟩

include G hj ht hw hr ha hb hv hd in
theorem Context.hit_at (n : ℕ) :
    ∃ z : A.RealV, z.val.val = toFineLayer P.L (merge A g m n j (values w) v.val.val) ∧
      Anchored.size z.val ≤ U.rate T * (2:ℝ)^(-δ/2) * a * t := by
  have he : values (A.representative v.val) = v.val.val := rep_eq _
  have ht' := (apply_nonneg _ _).trans hv
  have hz₁ : Volume.large A 0 0 (2*P.κ) (values (A.representative v.val)) ≤ ENNReal.ofReal t := by
    rw [he]
    exact (large_double (Or.inl rfl)).trans
      ((Anchored.size_eq v.val).symm.trans_le (ENNReal.ofReal_le_ofReal hv))
  let W := U.rate T * (2:ℝ)^(-δ/2) * a * t
  let V := merge A g m n j (values w) (values (A.representative v.val))
  let q := relabelRemainder P.L 0 1 V
  have hz := source_input (show Δ₀.lev = 0 from rfl) v.val
  obtain ⟨hm,hf,_⟩ := G.ready.pinned_any F.critical (Or.inr rfl) hw hz hj.1 ht n
  have ho : AtMark A 1 (cover P.L {Δ₀}) V :=
    ⟨hm.1,fun Y hY => hm.2.1 Y (fun h => hY (subset_union_right.trans h)),hm.2.2⟩
  have ho' := relabel_support ho
  have h₀ : Δ₀ ∈ nextRegion P.L {Δ₀} := by
    have h := next_mem P.L (mem_singleton_self Δ₀)
    rwa [parent_origin P] at h
  have hg : Volume.large A 1 0 P.κ V ≤
      ENNReal.ofReal ((2:ℝ)^(-δ/2)) * Volume.large A 1 11 P.κ V :=
    PairPlan.distance (hw.1.1.1.image _) (hz.1.1.1.image _) hm hd (by norm_num : (0:ℝ) ≤ 10)
      (fun X => fieldNorm A.S.rg.h P.κ (V X))
      (fun X hx => by change V X = _ at hx; simp [hx,fieldNorm])
  have hl : Volume.large A 0 0 P.κ q ≤ ENNReal.ofReal W := by
    change Volume.large A 0 0 P.κ (relabelRemainder P.L 0 1 V) ≤ _
    unfold Volume.large
    rw [relabelRemainder_globalFieldNorm P.odd.pos _ _ _ (fun X _ => (ho.2.2 X).fixed.smooth 0)]
    have hu' := U.rate_pos T
    have hf' := hf.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb zero_le) hz₁ zero_le zero_le)
    refine hg.trans ((mul_le_mul_of_nonneg_left hf' zero_le).trans_eq ?_)
    unfold W
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hu'.le]
    ac_rfl
  have hn : 0 ≤ W := by have := U.rate_pos T; unfold W; positivity
  have hr' : RealData q :=
    (merge_real F.critical hr (show RealData (values (A.representative v.val)) by
      rw [he]; exact v.property) n j).relabel
  obtain ⟨z,hz',hs,_⟩ := real_vector hn hn ho' h₀ hr' hl ((PairPlan.mixed_le G.ready.mode _).trans hl)
  refine ⟨z,?_,hs⟩
  rw [hz',rename_apply,← he]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
