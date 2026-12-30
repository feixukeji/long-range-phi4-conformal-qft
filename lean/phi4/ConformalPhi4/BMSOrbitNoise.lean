import ConformalPhi4.BMSOrbitStep
import ConformalPhi4.BMSGaussianSymmetry
import ConformalPhi4.BMSRegulatorScale

/-! 临界轨道用的全场律及其在任意有限胞腔覆盖上的逐样本限制。 -/

open MeasureTheory Finset
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Layers Classical
noncomputable section

theorem pointBlock_eq {i : ℕ} {x : Blk} (hx : x.lev = i) {z : E3} (hz : z ∈ cb x) :
    pointBlock i z = x := by
  refine Blk.ext hx.symm (funext fun j => ?_)
  have h := hz j
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith [h.1, h.2]

theorem smooth_eq_on_block (x : Blk) {φ ψ : Sm}
    (h : Set.EqOn (φ : E3 → ℝ) (ψ : E3 → ℝ) (cb x)) :
    C2 x.pos (φ - ψ) = 0 := by
  apply le_antisymm _ (apply_nonneg _ _)
  refine C2_le _ le_rfl fun a _ z hz => ?_
  have he (y : E3) (hy : y ∈ cubeInterior x) : ((φ-ψ : Sm) : E3 → ℝ) y = 0 :=
    sub_eq_zero.mpr (h (cubeInterior_subset_cb _ hy))
  have hp := pa_loc (cubeInterior_open x) a he
  have hc : cube x.pos ⊆ {w | (pa a (φ-ψ) : E3 → ℝ) w = 0} := by
    rw [← closure_cubeInterior]
    exact closure_minimal (fun y hy => hp y hy) (isClosed_eq (sm_cont _) continuous_const)
  exact abs_nonpos_iff.mpr (hc hz)

namespace Orbit
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)

abbrev noise := Nz O.S.D O.S.par P.odd P.L180
abbrev full := normalizedNzFull O.S.D O.S.par P.odd P.L180

theorem law_eq (i : ℕ) : O.law i = (O.noise i).P.map (O.full i) := by
  let M := fluctuationLawOfNoise O.S.D O.S.par P.odd P.L180 i (O.J i).D
    (congrFun (O.norm.gamma i))
  exact centeredGaussianSm_ext (O.J i).M.gaussian M.gaussian (O.J i).M.centered M.centered
    fun x y => ((O.J i).M.covariance x y).trans (M.covariance x y).symm

theorem full_meas (i : ℕ) : Measurable (O.full i) :=
  normalizedNzFull_measurable O.S.D O.S.par P.odd P.L180 i

theorem full_eq (i : ℕ) (ω : (O.noise i).Ω) (A : Finset (O.noise i).C) {x : Blk}
    (hx : x.lev = i) (hA : (O.noise i).nr x ⊆ A) :
    Set.EqOn (O.full i ω : E3 → ℝ) (O.scale i ((O.noise i).fs A ω) : E3 → ℝ) (cb x) := by
  intro y hy
  have h : (O.noise i).nr (pointBlock i y) ⊆ A := by rw [pointBlock_eq hx hy]; exact hA
  have he := normalizedNzFull_eq O.S.D O.S.par P.odd P.L180 i ω y A h
  have hl := zero_lt_one.trans P.L1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, O.S.M.delta] at he
  rw [Real.rpow_natCast] at he
  exact he

theorem full_restrict (i : ℕ) (ω : (O.noise i).Ω) (A : Finset (O.noise i).C) {X : Finset Blk}
    (hx : ∀ x ∈ X, x.lev = i) (hA : ∀ x ∈ X, (O.noise i).nr x ⊆ A) :
    restrictSmooth O.S.par.σ O.S.rg.hσ X (O.full i ω) =
    restrictSmooth O.S.par.σ O.S.rg.hσ X (O.scale i ((O.noise i).fs A ω)) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext x
  apply WithLp.ofLp_injective
  funext a
  let φ := O.full i ω
  let ψ := O.scale i ((O.noise i).fs A ω)
  change smoothL2 x.val (pa a.val φ) = smoothL2 x.val (pa a.val ψ)
  apply Lp.ext
  filter_upwards [smoothL2_ae x.val (pa a.val φ), smoothL2_ae x.val (pa a.val ψ),
    ae_restrict_mem (cb_meas x.val)] with z hφ hψ hz
  rw [hφ,hψ]
  have he : C2 x.val.pos (φ-ψ) = 0 :=
    smooth_eq_on_block x.val (O.full_eq i ω A (hx x.val x.property) (hA x.val x.property))
  have hp := eq_zero_of_C2 he a.val z (cb_sub_cube hz)
  rw [map_sub] at hp
  exact sub_eq_zero.mp hp

theorem full_p (i : ℕ) (ω : (O.noise i).Ω) (A : Finset (O.noise i).C) {x : Blk}
    (hx : x.lev = 0) (hA : (O.noise i).nr (liftB i x) ⊆ A) :
    (fld O.S.par P.L P.odd).p x (O.full i ω - O.scale i ((O.noise i).fs A ω)) = 0 := by
  change pn _ _ _ _ = _
  rw [pn_apply, hx, lv_zero]
  have hp : (liftB i x).lev = i := by simp [liftB,hx]
  exact mul_eq_zero_of_right _ (smooth_eq_on_block (liftB i x) (O.full_eq i ω A hp hA))

theorem full_K (i : ℕ) (ω : (O.noise i).Ω) (A : Finset (O.noise i).C) {X : Finset Blk}
    (hx : ∀ x ∈ X, x.lev = 0) (hA : ∀ x ∈ X, (O.noise i).nr (liftB i x) ⊆ A) (φ : Sm) :
    O.kReal i X (O.full i ω + O.scale i φ) = O.K (liftX i X) ((O.noise i).fs A ω + φ) := by
  rw [O.K_lift i hx, map_add]
  have h := restrictSmooth_level_loc O.S.par (L := P.L) O.S.rg.hσ hx
    (fun x h => O.full_p i ω A (hx x h) (hA x h))
  rw [lv_zero,lv_zero] at h
  unfold kReal kNorm
  simp only [map_add]
  exact congrArg (fun v => (stepInputK P.L 0 (O.D i).C (O.x i) X
      (v + restrictSmooth O.S.rg.σ O.S.rg.hσ X (O.scale i φ))).re) h

end Orbit
end
end ConformalPhi4.BMS
