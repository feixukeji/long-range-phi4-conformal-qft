import ConformalPhi4.WardCenterRead

/-! The projected inequalities in the mixed norm. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
variable {v : A.V Δ₀} {δ : ℝ} (hv : v ∈ A.physical Δ₀ δ)
  (H : A.Critical g m) (hr : A.WickReady) (hm : ModeReady P ε) (hL : (4096:ℝ)^9 ≤ P.L)
  (E : Operators A g m C B k Δ₀)

theorem marked_input (v : A.V Δ₀) :
    Volume.Input A P.κ {Δ₀} (A.representative v) := by
  have h := Anchored.spec v
  have he : Volume.values (A.representative v) = v.val := rep_eq v
  rw [Volume.Input,he]
  exact ⟨Wick.single_poly P.L rfl,⟨h.support,fun X hx =>
    h.anchor X (mt singleton_subset_iff.mpr hx),h.regular⟩,h.field,h.star⟩

include hv in
lemma marked_parity : Volume.Parity A (δ:ℂ) (Volume.values (A.representative v)) := by
  have he : Volume.values (A.representative v) = v.val := rep_eq v
  rw [he]
  intro X φ
  have h := congrArg (fun x : A.V Δ₀ => x.val X φ) ((physical_iff v).mp hv).2.2
  exact h.trans (show δ • v.val X φ = (δ:ℂ) * v.val X φ from Complex.real_smul)

def centerMain (E : Operators A g m C B k Δ₀) : Module.End ℝ (A.V Δ₀) :=
  (A.move (parent_origin P)).comp E.main

lemma main_val {o : Output g m k v} (he : E.main v = o.main) :
    (centerMain E v).val = toFineLayer P.L o.line.bare := by
  rw [centerMain,LinearMap.comp_apply,move_val,he,o.main_eq,rename_apply]

lemma transfer_cost (v r : A.V Δ₀) (F : Volume.Data A)
    (he : r.val = toFineLayer P.L F) {b : ℝ} (hb : 0 ≤ b)
    (hh : Volume.large A 1 0 P.κ F ≤ ENNReal.ofReal b * fieldSize A 0 (A.representative v))
    (ht : Volume.star A 1 0 F ≤ ENNReal.ofReal b *
      (starSize A 0 (A.representative v) + ENNReal.ofReal (P.starCost * ε^(9/4:ℝ)) *
        fieldSize A 0 (A.representative v))) (hm : ModeReady P ε) :
    A.combined r ≤ 2 * b * A.combined v := by
  have hr := (Anchored.spec r).regular
  rw [he] at hr
  have hs := rename_smooth P.odd hr
  have h₁ : Anchored.size r ≤ b * Anchored.size v := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (apply_nonneg _ _))).mp
    rw [Anchored.size_eq,he,rename_apply,relabelRemainder_globalFieldNorm P.odd.pos _ _ _ hs,
      ENNReal.ofReal_mul hb,rep_size]
    exact hh
  have h₂ : Anchored.starNorm r ≤ b * A.mixInput v := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (mix_nonneg _))).mp
    rw [Anchored.star_eq,he,rename_apply,relabelRemainder_globalZeroNorm P.odd.pos _ _ hs,
      ENNReal.ofReal_mul hb,mix_eq]
    exact ht
  apply max_le
  · linarith only [h₂,mul_le_mul_of_nonneg_left (mixed_bound v hm) hb]
  · have hu : ε^2 * Anchored.size v ≤ A.combined v := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ε),
      mul_le_mul_of_nonneg_left hu hb,mul_nonneg hb (combined_nn v)]

def oddRate (P : Plan N) (ε : ℝ) :=
  Volume.oddPrice P.c P.G P.K₀ * (P.L:ℝ)^(-(3*scalingDimension ε))
def evenRate (P : Plan N) (ε : ℝ) :=
  Volume.evenPrice P.c P.G P.K₀ * (P.L:ℝ)^(-(2*scalingDimension ε+2))

theorem oddRate_pos (P : Plan N) (ε : ℝ) : 0 < oddRate P ε :=
  mul_pos (Volume.oddPrice_pos P.kp) (Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _)
theorem evenRate_pos (P : Plan N) (ε : ℝ) : 0 < evenRate P ε :=
  mul_pos (Volume.evenPrice_pos P.kp) (Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _)

include H E hm hL in
theorem Critical.one_bound (hv : v ∈ A.physical Δ₀ (-1)) {r : A.V Δ₀}
    (he : r.val = toFineLayer P.L (A.partOne g m k v)) :
    A.combined (centerMain E v - r) ≤ 2 * oddRate P ε * A.combined v := by
  obtain ⟨o,_,ho⟩ := E.realize v
  have hp := marked_parity hv
  rw [Complex.ofReal_neg,Complex.ofReal_one] at hp
  obtain ⟨hf,ht⟩ := Volume.odd_at hL hm.1.1 hm.1.2 A g m H k _ _ (marked_input v)
    hp Δ₀ (mem_singleton_self _) 0 origin_cube true (origin_center P.odd) o.K o.line
  refine transfer_cost v _ (o.line.bare - A.partOne g m k v) ?_ (oddRate_pos P ε).le hf ht hm
  rw [Submodule.coe_sub,main_val E ho,he,map_sub]

include H E hm hL in
theorem Critical.two_bound (hv : v ∈ A.physical Δ₀ 1) {r : A.V Δ₀}
    (he : r.val = toFineLayer P.L (A.partTwo g m k v)) :
    A.combined (centerMain E v - r) ≤ 2 * evenRate P ε * A.combined v := by
  obtain ⟨o,_,ho⟩ := E.realize v
  have hp := marked_parity hv
  rw [Complex.ofReal_one] at hp
  obtain ⟨hf,ht⟩ := Volume.even_at hL hm.1.1 hm.1.2 A g m H k _ _ (marked_input v)
    hp Δ₀ (mem_singleton_self _) 0 origin_cube (origin_center P.odd) o.K o.line
  refine transfer_cost v _ (o.line.bare - A.partTwo g m k v) ?_ (evenRate_pos P ε).le hf ht hm
  rw [Submodule.coe_sub,main_val E ho,he,map_sub]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
