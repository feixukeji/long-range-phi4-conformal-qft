import ConformalQFT.MeshProjection
import ConformalPhi4.BMS.Regularity

/-! Preservation of real mesh inputs. Kernel values are real at every
site, and the support condition extends reality of the remainder to
every set occurring in the finite step. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ComplexConjugate

variable {L σ : ℕ} {hσ : 2 ≤ σ}

def Input.IsReal (u : Input σ hσ) (L j : ℕ) : Prop :=
  u.g.im = 0 ∧ u.m.im = 0 ∧ (∀ p z, (u.w p z).im = 0) ∧
    ∀ X, IsPoly L j X → ∀ φ, (u.R X φ).im = 0

section
variable {X : Finset Blk} {g m : ℂ} {w : Kernels} {u : Input σ hσ}

private lemma potential_conj (hg : conj g = g) (hm : conj m = m) (M : ℕ)
    (Y : Finset Site) (b : ℝ) (φ : BMS.Field σ hσ X) :
    conj (meshPotential M Y g m b φ) = meshPotential M Y g m b φ := by
  simp only [meshPotential, onsite, map_sum, map_div₀, map_pow, map_natCast,
    map_add, map_mul, hg, hm, Complex.conj_ofReal]

private lemma weighted_conj (hg : conj g = g) (hm : conj m = m)
    (hw : ∀ p z, conj (w p z) = w p z) (M L i : ℕ) (C : Site → ℝ) (φ : BMS.Field σ hσ X) :
    conj (Q.weighted M L i g m C w φ) = Q.weighted M L i g m C w φ := by
  rw [Q.weighted, map_mul, ← Complex.exp_conj, map_neg, potential_conj hg hm]
  unfold meshQ
  split <;> simp only [pairValue, wickPair, map_div₀, map_sum, map_sub, map_mul, map_pow,
    map_natCast, map_ofNat, map_zero, Complex.conj_ofReal, hg, hw]

private lemma probes_conj (hu : u.IsReal L 0) (hR : Reality.RealData u.R)
    (P : Measure Sm) (b : ℝ) (Y : Finset Blk) (i : Fin 6) :
    conj (probes u P b Y i) = probes u P b Y i := by
  have h (φ : BMS.Field σ hσ Y) (j : ℕ) :
      conj (iteratedDeriv j (fun t : ℝ => averagedR P (restrictSmooth σ hσ Y) (u.R Y) (t • φ)) 0) =
        iteratedDeriv j (fun t : ℝ => averagedR P (restrictSmooth σ hσ Y) (u.R Y) (t • φ)) 0 := by
    refine Reality.real_deriv (fun t => ?_) _ _
    rw [averagedR, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun _ => hR Y _)
  unfold probes extractR
  refine Reality.remainder_real (Complex.conj_eq_iff_im.mpr hu.1)
    (Complex.conj_eq_iff_im.mpr hu.2.1) (h _ _) (h _ _) (h _ _) (fun j => ?_) _ _
  simp only [map_div₀, map_sub, map_ofNat, h]

private lemma path_conj (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ) (P : Measure Sm)
    (hu : u.IsReal L 0) (hR : Reality.RealData u.R) (hx : IsPoly L 1 X)
    (φ : BMS.Field σ hσ X) :
    conj (Mesh.Step.path F s ho k P u 1 X φ) = Mesh.Step.path F s ho k P u 1 X φ := by
  have hg := Complex.conj_eq_iff_im.mpr hu.1
  have hm := Complex.conj_eq_iff_im.mpr hu.2.1
  have hw (p z) := Complex.conj_eq_iff_im.mpr (hu.2.2.1 p z)
  have ha := probes_conj hu hR P
  simp only [Mesh.Step.path, if_pos hx, Mesh.Step.counter_one, Mesh.Step.vacuum_one]
  apply Reality.real_finite
  · intro x
    unfold Mesh.Step.omitted
    split <;> simp only [← Complex.exp_conj, map_neg, potential_conj hg hm, map_one]
  · intro Y ζ
    unfold Mesh.Step.factorK
    split
    · rw [double_one, Input.activity, map_add, weighted_conj hg hm hw, hR Y]
    · exact map_zero _
  · intro x ζ
    unfold Mesh.Step.factorP
    split <;> simp only [single_one, localDifference, map_sub, ← Complex.exp_conj, map_neg,
      potential_conj hg hm, map_zero]
  · intro W l
    split
    · simp only [meshExtract, meshExtractQ, qVacuum, onsite, meshExtractR, extractionValue,
        extractionPolynomial, scalePower, map_sum, map_add, map_mul, map_div₀, map_pow,
        map_natCast, map_ofNat, Complex.conj_ofReal, hg, ha]
    · exact map_zero _
  · intro l
    simp only [meshVacuum, qVacuum, rVacuum, wickConstant, scalePower, map_sum, map_add,
      map_mul, map_div₀, map_pow, map_natCast, map_ofNat, Complex.conj_ofReal, hg, ha]

end

theorem real_step (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ) (P : Measure Sm) (u : Input σ hσ)
    (hs : SupportedOnPolymers L 0 u.R) (hu : u.IsReal L 0) : (meshStep F s ho k P u).IsReal L 1 := by
  have hR : Reality.RealData u.R := by
    intro X φ
    by_cases hx : IsPoly L 0 X
    · exact Complex.conj_eq_iff_im.mpr (hu.2.2.2 X hx φ)
    rw [hs X hx φ, map_zero]
  let v := meshStep F s ho k P u
  have hg := Complex.conj_eq_iff_im.mpr hu.1
  have hm := Complex.conj_eq_iff_im.mpr hu.2.1
  have hgm : conj v.g = v.g ∧ conj v.m = v.m := by
    simp only [v, meshStep, meshCouplings, scalePower, map_mul, map_sub, map_pow, map_ofNat,
      map_sum, Complex.conj_ofReal, hg, hm, probes_conj hu hR P, and_self]
  have hw (p z) : conj (v.w p z) = v.w p z := by
    simp only [v, meshStep, Pi.add_apply, nextKernel, transferKernel, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (hu.2.2.1 p z)]
  refine ⟨Complex.conj_eq_iff_im.mp hgm.1, Complex.conj_eq_iff_im.mp hgm.2,
    fun p z => Complex.conj_eq_iff_im.mp (hw p z), fun X hx φ => ?_⟩
  apply Complex.conj_eq_iff_im.mp
  change conj (Mesh.Step.path F s ho k P u 1 X φ -
    Q.weighted (L^k*L) L 1 v.g v.m (Shell.covariance F s ((3-2*s)/2) L (k+1)) v.w φ) = _
  rw [map_sub, path_conj F s ho k P hu hR hx φ, weighted_conj hgm.1 hgm.2 hw]
  rfl

end ConformalQFT.Lattice.Mesh
