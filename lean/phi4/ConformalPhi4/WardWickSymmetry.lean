import ConformalPhi4.WardWickGlobal
import ConformalPhi4.WardModeCenter

/-! Reflection invariance of a Wick insertion at the center, including
the passage from an almost-everywhere statement to the point value. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}
open FSp
variable {i : Fin 3} {g m : ℂ} {v : ℝ}

lemma origin_trace (x : X) (hx : x.val = Δ₀)
    (y : Mirror.mirror i X) (hy : y.val = Δ₀)
    {φ : Field σ hσ X} {ψ : Field σ hσ (Mirror.mirror i X)}
    (hr : Mirror.Rel i φ ψ) :
    evaluate y 0 ψ = evaluate x 0 φ := by
  have hm : y.val = reflectBlock i x.val := by rw [hx,hy,Mirror.reflect_origin]
  have h := hr.trace x y hm (zeroIndex 2)
  rw [← restrict_cubeInterior] at h
  have h₁ (l : Blk) : cubeInterior l ⊆ cube l.pos := by
    rw [← closure_cubeInterior]; exact subset_closure
  have h₂ : Continuous (reflectE i) := by
    apply continuous_pi
    intro j
    simp only [reflectE_apply]
    split_ifs <;> fun_prop
  have h₃ : Set.MapsTo (reflectE i) (cubeInterior y.val) (cubeInterior x.val) := by
    rw [Set.mapsTo_iff_subset_preimage,Mirror.interior,hm]
  have h₄ : (0 : E3) ∈ cubeInterior y.val := by
    rw [hy]
    intro j _
    norm_num [Δ₀]
  have he := Measure.eqOn_open_of_ae_eq h (cubeInterior_open y.val)
    (((fieldHasTraces ψ).1 y (zeroIndex 2)).1.mono (h₁ y.val))
    (continuousOn_const.mul ((((fieldHasTraces φ).1 x (zeroIndex 2)).1.mono (h₁ x.val)).comp
      h₂.continuousOn h₃))
  have h₀ : reflectE i 0 = 0 := by ext j; simp
  simpa [evaluate,zeroIndex,h₀] using he h₄

theorem symmetric (j : Power) (i : Fin 3) :
    Mirror.Symmetric i (atom (hσ := hσ) Δ₀ 0 j g m v) := by
  intro X φ ψ hr
  have hzero : Mirror.mirror i {Δ₀} = {Δ₀} := by
    rw [Mirror.mirror,image_singleton,Mirror.reflect_origin]
  by_cases hx : X = {Δ₀}
  · have h : Δ₀ ∈ X := by rw [hx]; simp
    have hy : Mirror.mirror i X = {Δ₀} := by rw [hx,hzero]
    have h' : Δ₀ ∈ Mirror.mirror i X := by rw [hy]; simp
    rw [atom,atom,dif_pos h',dif_pos h,if_pos hx,if_pos hy,mark,mark,poly,poly,
      origin_trace ⟨Δ₀,h⟩ rfl ⟨Δ₀,h'⟩ rfl hr,hr.match_potential rfl]
  · have hy : Mirror.mirror i X ≠ {Δ₀} :=
      fun he => hx (Mirror.injX i (he.trans hzero.symm))
    rw [off hx,off hy]

def Power.sign : Power → ℝ
  | .linear => -1
  | .square | .fourth => 1

lemma parity (y : Blk) {z : E3} (hz : z ∈ cube y.pos) (j : Power)
    (X : Finset Blk) (φ : Field σ hσ X) :
    atom y z j g m v X (-φ) = j.sign • atom y z j g m v X φ := by
  by_cases h : X = {y}
  · subst X
    have he : evaluate (anchor y) z (-φ) = -evaluate (anchor y) z φ :=
      map_neg (Spatial.atPoint (hσ := hσ) (anchor y) (zeroIndex 2) z hz) φ
    rw [at_anchor,mark,mark,poly,poly,he,potential_neg MeasurableSet.univ]
    cases j <;> simp [Power.sign,Power.poly,wick2,wick4]; ring
  · rw [off h,smul_zero]

end
end ConformalPhi4.BMS.Wick
