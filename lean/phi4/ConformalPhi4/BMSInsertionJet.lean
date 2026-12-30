import ConformalPhi4.BMSInsertionRegion
import ConformalPhi4.InsTaylor

/-! B23 的四次衰减与插入代价。 -/
open Finset MeasureTheory
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
noncomputable section

theorem c2_le_direction {σ : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {x : Blk} (hx : x ∈ Z) (φ : Sm) :
    C2 x.pos φ ≤ directionNorm σ hσ Z (restrictSmooth σ hσ Z φ) := by
  refine C2_le _ (apply_nonneg _ _) fun a ha y hy => ?_
  have h := trace_le_direction (restrictSmooth σ hσ Z φ) ⟨x,hx⟩ ⟨a,mem_mi.mpr ha⟩ hy
  rwa [trace_restrictSmooth φ _ _ hy] at h

namespace Orbit
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)
variable {i : ℕ} {Z W : Finset Blk}

theorem scaled_potential (hZ : IsPoly P.L (i+1) Z) (hW : W ⊆ kids P.L Z) (φ : Sm) :
    potential (blockRegion Z \ scaledRegion P.L W)
      ((((P.L:ℝ)^e : ℝ) : ℂ) * (O.x i).g)
      ((((P.L:ℝ)^((3+e)/2) : ℝ) : ℂ) * (O.x i).m) ((O.D i).Cp 0)
      (O.fieldAt Z (O.scale (i+1) φ)) =
      ((∑ x ∈ kids P.L Z \ W, O.Vt x φ : ℝ) : ℂ) := by
  let X := kids P.L Z \ W
  have hh (x : Blk) (hx : x ∈ X) : x.lev = i := kids_level P.odd hZ.2 x (mem_sdiff.mp hx).1
  have hs (x : Blk) (hx : x ∈ X) : O.Vt x φ =
      ∫ y in (P.L:ℝ)⁻¹ • cb x, O.density i (O.scale (i+1) φ) y := by
    rw [Vt,hh x hx,O.fineT_scale i (hh x hx)]
  rw [O.xg,O.xm,← Complex.ofReal_mul, ← Complex.ofReal_mul, sum_congr (rfl : X=X) hs,
    scaled_integral P.odd hZ.2 (show X ⊆ kids P.L Z from sdiff_subset) _ (O.density_ct _ _)]
  unfold potential
  rw [← scaled_erase P.odd hZ.2 hW, Complex.ofReal_sum]
  rw [← sum_coe_sort Z (fun l => ((∫ y in scaledRegion P.L X ∩ cb l,
    O.density i (O.scale (i+1) φ) y : ℝ) : ℂ))]
  refine sum_congr rfl fun l _ => ?_
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun ((scaled_meas P.odd.pos X).inter (cb_meas l.val))
  intro y hy
  have ht := trace_restrictSmooth (hσ := O.S.rg.hσ) (O.scale (i+1) φ) l
    (zeroIndex 2) (cb_sub_cube hy.2)
  have h₀ : pa (zeroIndex 2).val (O.scale (i+1) φ) = O.scale (i+1) φ := pa_zero _
  rw [h₀] at ht
  dsimp only [fieldAt,density,largeG,largeM,wc]
  erw [ht]
  unfold wick4 wick2
  push_cast
  ring

theorem decay (he : P.A*e ≤ 1) (hZ : IsPoly P.L (i+1) Z) (h8 : Z.card ≤ 8)
    (hW : W ⊆ kids P.L Z) (φ f : Sm) (hf : ∀ l ∈ Z, O.fldO.p l f ≤ 1) :
    JetK.J (fun s : ℝ => ((Real.exp (-∑ x ∈ kids P.L Z \ W, O.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 ≤
      2^8 * Real.exp (-(O.S.gbar/4) * quarticOn (blockRegion Z \ scaledRegion P.L W)
        (O.fieldAt Z (O.scale (i+1) φ))) := by
  let Y := blockRegion Z \ scaledRegion P.L W
  have hy : MeasurableSet Y := (region_meas Z).diff (scaled_meas P.odd.pos W)
  have hs := ((O.local_est i).stability Z (i+1) hZ.2 Y hy Set.sdiff_subset _ _
    (O.coupling6 he i)).2.2
  let V := potential (hσ := O.S.rg.hσ) (X := Z) Y
    ((((P.L:ℝ)^e : ℝ) : ℂ) * (O.x i).g)
    ((((P.L:ℝ)^((3+e)/2) : ℝ) : ℂ) * (O.x i).m) ((O.D i).Cp 0)
  have hv : ContDiff ℝ 9 V := (O.traceBound hZ.2).potential_smooth hy _ _ _
  have hdir (x : Blk) (hx : x ∈ Z) : C2 x.pos (O.scale (i+1) f) ≤ O.S.rg.h := by
    have h := local_direction O.S.par (L := P.L) (x := x) (hf x hx)
    rw [hZ.2 x hx] at h
    exact h
  have hjet := jet_restrict hv.neg.cexp O.hpos (O.scale (i+1) φ) (O.scale (i+1) f) hdir
  have heq : (fun s : ℝ => ((Real.exp (-∑ x ∈ kids P.L Z \ W, O.Vt x (φ + s • f)) : ℝ) : ℂ)) =
      fun s : ℝ => Complex.exp (-V (O.fieldAt Z (O.scale (i+1) φ + s • O.scale (i+1) f))) := by
    funext s
    rw [Complex.ofReal_exp, Complex.ofReal_neg, ← map_smul, ← map_add]
    exact congrArg (fun t => Complex.exp (-t)) (O.scaled_potential hZ hW _).symm
  rw [heq]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine (hjet.trans (stableJet hs _)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h8) (Real.exp_pos _).le

theorem half_reg (hZ : IsPoly P.L (i+1) Z) (φ : Sm) :
    largeReg (P.κ/2) (O.fieldAt Z (O.scale (i+1) φ)) =
      Real.exp (∑ l ∈ Z, O.fldO.Q l φ / 2) := by
  have hg := largeReg_level O.S.par P.odd O.S.rg.hσ hZ.2 φ
  simp only [Fld.G, ← Real.exp_sum] at hg
  have ht := Real.exp_injective hg
  unfold largeReg
  erw [← sum_div, ← ht]
  congr 1
  change P.κ / 2 * _ = P.κ * _ / 2
  ring

theorem field_insert (hZ : IsPoly P.L (i+1) Z) (h8 : Z.card ≤ 8) (hw : W.card ≤ 8)
    {l : Blk} (hl : l ∈ Z) (φ : Sm) :
    O.fldO.p l φ ≤ P.Gh / P.c *
      Real.exp (1/8 * O.S.gbar * quarticOn (blockRegion Z \ scaledRegion P.L W)
        (O.fieldAt Z (O.scale (i+1) φ))) *
        Real.exp (∑ l ∈ Z, O.fldO.Q l φ / 2) := by
  obtain ⟨k,b,H⟩ := (P.est e ⟨O.S.sm.range.1,O.S.sm.bms⟩ _ O.S.coupling_range
    (O.J i).D (O.J i).M).2.2
  let F := O.fieldAt Z (O.scale (i+1) φ)
  let Y := blockRegion Z ∩ scaledRegion P.L W
  have hy : MeasurableSet Y := (region_meas _).inter (scaled_meas P.odd.pos _)
  have heq : blockRegion Z \ Y = blockRegion Z \ scaledRegion P.L W := by
    ext x
    simp only [Y,Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hv : (1/2:ℝ≥0∞) ≤ volume (blockRegion Z \ Y) := by
    rw [heq]
    exact scaled_volume_ge ((by decide : 4 ≤ 180).trans P.L180) hZ.1.1 hw
  have h := H.pointwiseField _ _ hZ h8 _ hy Set.inter_subset_left hv F 1 (by decide)
  rw [heq, pow_one] at h
  norm_num only [Nat.cast_one, neg_div] at h
  change pn O.S.par P.L l φ ≤ _
  rw [pn_apply,hZ.2 l hl,inv_mul_le_iff₀ (Flow.FC.hpos _), ← O.half_reg hZ]
  refine (c2_le_direction hl _).trans (h.trans_eq ?_)
  change _ = (P.c * O.S.gbar ^ (-(1/4):ℝ)) * _
  have hc := P.cp
  dsimp only [F]
  field_simp
  ring!

end Orbit
end
end ConformalPhi4.BMS
