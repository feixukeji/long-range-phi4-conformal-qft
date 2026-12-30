import ConformalPhi4.WardBulkShift
import ConformalPhi4.WardBulkKernelBound

/-! Symmetries and smooth-field evaluation of the double integral. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ContDiff ComplexConjugate
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical Projection Spatial
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000
variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (x y : X)
  (B : TraceBound σ hσ X) {h : ℝ} {g m c : ℝ}
  {w : E3 → ℝ} (hw : Continuous w)
  (hX : ∀ i ∈ X, i.lev = 0) (hh : 0 < h)
local notation "VX" => Field σ hσ X
open MeasureTheory.Measure
variable {Y : Finset Blk} {φ : Field σ hσ X} {ψ : Field σ hσ Y}

lemma pair_real (w : E3 → ℝ) (g m c : ℝ) (φ : VX) :
    conj (pairAverage w g m c φ) = pairAverage w g m c φ := by
  rw [pairAverage,← integral_conj]
  simp only [pairBody,map_mul,Complex.conj_ofReal]

include hX in
lemma pair_even (w : E3 → ℝ) (g m c : ℝ) (φ : VX) :
    pairAverage w g m c (-φ) = pairAverage w g m c φ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (tX_meas X)] with z hz
  obtain ⟨a,ha,b,hb,h₁,h₂,_⟩ := hz
  rw [body_on ⟨a,ha⟩ ⟨b,hb⟩ hX h₁ h₂,body_on ⟨a,ha⟩ ⟨b,hb⟩ hX h₁ h₂,
    slope_flip _ (cb_sub_cube h₁),slope_flip _ (cb_sub_cube h₂)]
  ring

include hX in
lemma pair_smooth (w : E3 → ℝ) (g m c : ℝ) (ζ : Sm) :
    pairAverage w g m c (restrictSmooth σ hσ X ζ) =
      ∫ z in tX X, (w (z.1-z.2) : ℂ) * (Ward1.v1 g m c ((ζ:E3 → ℝ) z.1) : ℂ) *
        (Ward1.v1 g m c ((ζ:E3 → ℝ) z.2) : ℂ) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (tX_meas X)] with z hz
  obtain ⟨a,ha,b,hb,h₁,h₂,_⟩ := hz
  rw [body_on ⟨a,ha⟩ ⟨b,hb⟩ hX h₁ h₂,
    slope_smooth _ _ _ _ _ (cb_sub_cube h₁),slope_smooth _ _ _ _ _ (cb_sub_cube h₂)]

lemma pair_isometry (T : E3 ≃ᵐ E3)
    (hT : MeasurePreserving (T.prodCongr T) (volume.restrict (tX Y)) (volume.restrict (tX X)))
    (hv : fieldValue ψ =ᵐ[volume] (fun z => fieldValue φ (T z)))
    (hw : ∀ x y, w (T x-T y) = w (x-y)) (g m c : ℝ) :
    pairAverage w g m c ψ = pairAverage w g m c φ := by
  rw [pairAverage,pairAverage,← hT.map_eq,integral_map_equiv]
  have hf : ∀ᵐ z ∂(volume : Measure (E3 × E3)), fieldValue ψ z.1 = fieldValue φ (T z.1) := by
    rw [volume_eq_prod]; exact quasiMeasurePreserving_fst.ae_eq hv
  have hs : ∀ᵐ z ∂(volume : Measure (E3 × E3)), fieldValue ψ z.2 = fieldValue φ (T z.2) := by
    rw [volume_eq_prod]; exact quasiMeasurePreserving_snd.ae_eq hv
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hf,ae_restrict_of_ae hs] with z h₁ h₂
  simp only [show (T.prodCongr T) z = (T z.1,T z.2) from rfl,pairBody,h₁,h₂,hw]

lemma reflect_rel {i : Fin 3}
    (h : RelatedFields (reflectBlock i) (reflectE i) (fun a => (-1:ℝ)^a i) φ ψ) :
    Mirror.Rel i φ ψ := by
  intro x y he
  rcases y with ⟨y,hy⟩
  change y = _ at he
  subst y
  exact h x hy

def halfShell (D : DCutoff) (z : E3) := (D.shell : E3 → ℝ) z / 2

lemma shell_reflect (D : DCutoff) (i : Fin 3) (x y : E3) :
    halfShell D (reflectE i x - reflectE i y) = halfShell D (x-y) := by
  rw [← Mirror.sub,halfShell,halfShell,D.shell_eq,D.shell_eq]
  exact congrArg (· / 2) (D.u_invariant (reflectCoordIso i) (DCutoff.euclid (x-y)))

lemma shell_bound (D : DCutoff) (z : E3) : |halfShell D z| ≤ D.supD [] := by
  have h := CD.le_supAbs (pw_cpt D.shell_compact []) z
  rw [pw_nil] at h
  rw [halfShell,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_self (abs_nonneg _) one_le_two).trans h

end
end ConformalPhi4.BMS.Wick
