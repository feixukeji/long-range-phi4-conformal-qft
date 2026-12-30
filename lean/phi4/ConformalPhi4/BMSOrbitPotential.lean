import ConformalPhi4.BMSOrbitNoise
import ConformalPhi4.BMSExtractionSymmetry
import ConformalPhi4.ShapeSm
import ConformalPhi4.PotBd

/-! 升层前后的 Wick 块势与实际抽取恒等式。 -/
open Finset MeasureTheory
open scoped Pointwise
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Layers Classical
noncomputable section

def wc (g m c x : ℝ) := g*x^4 + (m-6*g*c)*x^2 + (3*g*c^2-m*c)

theorem wc_scale {L : ℕ} (hl : 0 < L) (d g m c x : ℝ) :
    wc g m ((L:ℝ)^(-(2*d))*c) ((L:ℝ)^(-d)*x) =
      ((L:ℝ)^3)⁻¹ * wc ((L:ℝ)^(3-4*d)*g) ((L:ℝ)^(3-2*d)*m) c x := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  have hs : (L:ℝ)^(-(2*d)) = ((L:ℝ)^(-d))^2 := by
    rw [← Real.rpow_mul_natCast hp.le]
    congr 1
    push_cast
    ring
  have hq (n : ℕ) : (L:ℝ)^(3-(n:ℝ)*d) = (L:ℝ)^3 * ((L:ℝ)^(-d))^n := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast (L:ℝ) 3, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have h₄ := hq 4
  have h₂ := hq 2
  push_cast at h₄ h₂
  rw [hs,h₄,h₂]
  unfold wc
  field_simp

theorem lv_comp (P : CPar) {L : ℕ} (hL : 0 < L) (i j : ℕ) (φ : Sm) :
    lv P L j (lv P L i φ) = lv P L (i+j) φ := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  ext y
  rw [lv_apply, lv_apply, lv_apply, smul_smul, ← pow_add, ← mul_assoc, ← Real.rpow_add hp]
  rw [Nat.cast_add, add_mul, add_comm ((j:ℝ)*P.dφ)]

theorem loc_lift (P : CPar) {L : ℕ} (hL : Odd L) (i : ℕ) (x : Blk) (g m c : ℝ) (φ : Sm) :
    (fsp P L hL).loc (liftB i x) (FSp.cV g m c) φ =
    (fsp P L hL).loc x (FSp.cV g m c) (lv P L i φ) := by
  rw [loc_val, loc_val]
  change (∫ y in cb x, wc g m c ((lv P L (i+x.lev) φ : E3 → ℝ) y)) =
    ∫ y in cb x, wc g m c ((lv P L x.lev (lv P L i φ) : E3 → ℝ) y)
  rw [lv_comp P hL.pos]

namespace Orbit
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)
abbrev fldO := fld O.S.par P.L P.odd

def fineV (i : ℕ) (x : Blk) := O.space.loc x (FSp.cV (O.gk i) (O.μk i) (O.ck i))
def fineT (i : ℕ) (x : Blk) := O.space.loc x (FSp.cV (O.gk i) (O.μk i) (O.ct i))
def V (x : Blk) := O.fineV x.lev x
def Vt (x : Blk) := O.fineT x.lev x

theorem nice_fineV (i : ℕ) (x : Blk) : O.fldO.Nice {x} (O.fineV i x) :=
  FSp.loc_nice2 (O.good i).A_nonneg ((O.good i).coef (half_pos O.S.pos) x)

theorem nice_fineT (i : ℕ) (x : Blk) : O.fldO.Nice {x} (O.fineT i x) :=
  FSp.loc_nice2 (O.goodt i).A_nonneg ((O.goodt i).coef (half_pos O.S.pos) x)

theorem V_lift (i : ℕ) {x : Blk} (hx : x.lev = 0) (φ : Sm) :
    O.V (liftB i x) φ = O.fineV i x (O.scale i φ) := by
  unfold V fineV space
  rw [show (liftB i x).lev = i by simp [liftB,hx], loc_lift]

theorem Vt_lift (i : ℕ) {x : Blk} (hx : x.lev = 0) (φ : Sm) :
    O.Vt (liftB i x) φ = O.fineT i x (O.scale i φ) := by
  unfold Vt fineT space
  rw [show (liftB i x).lev = i by simp [liftB,hx], loc_lift]

theorem loc_norm {x : Blk} {i : ℕ} (h : x.lev = i) (g m c : ℝ) (φ : Sm) :
    O.space.loc x (FSp.cV g m c) φ = ∫ y in cb x, wc g m c ((O.scale i φ : E3 → ℝ) y) := by
  rw [space, loc_val, h]
  rfl

def largeG (i : ℕ) := (P.L:ℝ)^e * O.gk i
def largeM (i : ℕ) := (P.L:ℝ)^((3+e)/2) * O.μk i
def density (i : ℕ) (φ : Sm) (y : E3) :=
  wc (O.largeG i) (O.largeM i) ((O.D i).Cp 0) ((φ : E3 → ℝ) y)

theorem density_ct (i : ℕ) (φ : Sm) : Continuous (O.density i φ) := by
  unfold density wc
  have := sm_cont φ
  fun_prop

theorem fineT_scale (i : ℕ) {x : Blk} {j : ℕ} (hx : x.lev = j) (φ : Sm) :
    O.fineT i x φ = ∫ y in (P.L:ℝ)⁻¹ • cb x, O.density i (O.scale (j+1) φ) y := by
  have hp := zero_lt_one.trans P.L1
  rw [fineT, O.loc_norm hx, O.lv_next, ct]
  have hu := unscale_lv O.S.par P.odd (O.scale j φ)
  have hq : e = 3 - 4 * scalingDimension e := by unfold scalingDimension; ring
  have hm : (3+e)/2 = 3 - 2 * scalingDimension e := by unfold scalingDimension; ring
  have hv (y : E3) : (O.scale j φ : E3 → ℝ) y = (P.L : ℝ)^(-scalingDimension e) *
      (O.scale 1 (O.scale j φ) : E3 → ℝ) ((P.L:ℝ)⁻¹ • y) := by
    exact (congrArg (fun f : Sm => (f : E3 → ℝ) y) hu).symm
  have hf (y : E3) : wc (O.gk i) (O.μk i) ((P.L:ℝ)^(-(2*scalingDimension e)) * (O.D i).Cp 0)
      ((O.scale j φ : E3 → ℝ) y) =
    ((P.L:ℝ)^3)⁻¹ * O.density i (O.scale 1 (O.scale j φ)) ((P.L:ℝ)⁻¹ • y) := by
    rw [hv, wc_scale P.odd.pos, density, largeG, largeM, ← hq, ← hm]
  simp_rw [hf]
  rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos (volume : Measure E3)
    (O.density i (O.scale 1 (O.scale j φ))) _ (inv_pos.mpr hp)]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul, inv_pow, inv_inv]
  rw [inv_mul_cancel_left₀ (by positivity)]

theorem fineT_sum (i : ℕ) {l : Blk} (hl : l.lev = 1) (φ : Sm) :
    ∑ x ∈ kids P.L {l}, O.fineT i x φ =
    O.space.loc l (FSp.cV (O.largeG i) (O.largeM i) ((O.D i).Cp 0)) φ := by
  have hp := zero_lt_one.trans P.L1
  have hh (x : Blk) (hx : x ∈ kids P.L {l}) : x.lev = 0 := by
    have he := congrArg Blk.lev ((Bulk.kids_one P.odd hl).1 hx)
    simp only [up, hl] at he
    omega
  rw [sum_congr rfl (fun x hx => O.fineT_scale i (hh x hx) φ), O.loc_norm hl]
  let f := O.density i (O.scale 1 φ)
  let a := (Homeomorph.smulOfNeZero ((P.L:ℝ)⁻¹) (inv_ne_zero hp.ne') : E3 ≃ₜ E3).toMeasurableEquiv
  have he : (⋃ x ∈ kids P.L {l}, (P.L:ℝ)⁻¹ • cb x) = cb l := by
    rw [← Set.smul_set_iUnion₂, ← FSp.smul_cb P.odd (j := 0) hl, inv_smul_smul₀ hp.ne']
  change (∑ x ∈ kids P.L {l}, ∫ y in (P.L:ℝ)⁻¹ • cb x, f y) = ∫ y in cb l, f y
  rw [← he]
  symm
  apply integral_biUnion_finset
  · intro x _
    exact a.measurableSet_image.2 (cb_meas x)
  · intro x hx y hy hne
    exact (FSp.cb_disj hh hx hy hne).image (a.injective.injOn (s := Set.univ))
      (Set.subset_univ _) (Set.subset_univ _)
  · intro x hx
    refine (ct_cb (O.density_ct _ _) l).mono_set ?_
    rw [← (Bulk.kids_one P.odd hl).1 hx]
    exact shrink_cb P.odd x

end Orbit
end
end ConformalPhi4.BMS
