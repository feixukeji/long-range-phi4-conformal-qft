import ConformalQFT.MeshLine
import ConformalPhi4.BMS.AnalyticReadout

/-! Holomorphic readout along complex lines of mesh inputs. Two points of
the open set suffice to recover the affine averages, even when the line
origin lies outside the admissible domain. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal SchwartzMap Real FourierTransform

private lemma coefficients_diff {U : Set ℂ} (p : ℕ) (b : ℝ) (j : Fin 6)
    {g m r₀ r₂ r₄ : ℂ → ℂ} {mixed : Fin 3 → ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hm : DifferentiableOn ℂ m U)
    (h₀ : DifferentiableOn ℂ r₀ U) (h₂ : DifferentiableOn ℂ r₂ U) (h₄ : DifferentiableOn ℂ r₄ U)
    (hv : ∀ i, DifferentiableOn ℂ (mixed i) U) :
    DifferentiableOn ℂ (fun z =>
      remainderCoefficients p (g z) (m z) b (r₀ z) (r₂ z) (r₄ z) (fun i => mixed i z) j) U := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [remainderCoefficients, Matrix.cons_val] <;> fun_prop

private lemma probe_diff {n σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {U : Set ℂ}
    (hn : 9 ≤ n) (μ : Measure Sm) (u v : Input σ hσ) (hU : IsOpen U)
    (hav : ∀ z ∈ U,
      (∀ φ, Integrable (fun ζ => (u.line v z).R X (restrictSmooth σ hσ X ζ + φ)) μ) ∧
      ContDiff ℝ n (averagedR μ (restrictSmooth σ hσ X) ((u.line v z).R X)))
    (b : ℝ) (j : Fin 6) :
    DifferentiableOn ℂ (fun z => probes (u.line v z) μ b X j) U := by
  let J := fun i (f : BMS.Field σ hσ X) z => iteratedDeriv i (fun t : ℝ =>
    averagedR μ (restrictSmooth σ hσ X) ((u.line v z).R X) (t • f)) 0
  have hJ (i : ℕ) (hi : i ≤ n) (f : BMS.Field σ hσ X) : DifferentiableOn ℂ (J i f) U := by
    intro z hz
    obtain ⟨w,hw,hwz⟩ := BMS.Order.Line.second_point hU hz
    let a (y : ℂ) := (y-z)/(w-z)
    let G (y : ℂ) (t : ℝ) :=
      averagedR μ (restrictSmooth σ hσ X) ((u.line v y).R X) (t • f)
    have hdiff (y) (hy : y ∈ U) : ContDiff ℝ i (G y) :=
      ((hav y hy).2.comp (contDiff_id.smul contDiff_const)).of_le (by exact_mod_cast hi)
    have heq (y : ℂ) : G y = (1-a y) • G z + a y • G w := by
      funext t
      simp only [G, averagedR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (((hav z hz).1 _).const_mul _) (((hav w hw).1 _).const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      simp only [Input.line, a]
      have hne := sub_ne_zero.mpr hwz
      field_simp
      ring
    have hjet (y : ℂ) : iteratedDeriv i (G y) 0 =
        (1-a y)*iteratedDeriv i (G z) 0 + a y*iteratedDeriv i (G w) 0 := by
      have hz' : ContDiff ℝ i ((1-a y) • G z) := (hdiff z hz).const_smul (1-a y)
      have hw' : ContDiff ℝ i (a y • G w) := (hdiff w hw).const_smul (a y)
      rw [heq y, iteratedDeriv_add hz'.contDiffAt hw'.contDiffAt,
        iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field, smul_eq_mul, smul_eq_mul]
    change DifferentiableWithinAt ℂ (fun y => iteratedDeriv i (G y) 0) U z
    rw [funext hjet]
    unfold a
    fun_prop
  let Y := fun i => restrictSmooth σ hσ X (crdF i (bar X i))
  let e := restrictSmooth σ hσ X (cst 1)
  have h₂ := hJ 2 (by omega)
  refine coefficients_diff X.card b j (g := fun z => u.g + z*v.g) (m := fun z => u.m + z*v.m)
    (mixed := fun i z => (J 2 (e+Y i) z - J 2 e z - J 2 (Y i) z)/2)
    (by fun_prop) (by fun_prop) (hJ 0 (by omega) e) (h₂ e) (hJ 4 (by omega) e) ?_
  exact fun i => (((h₂ (e+Y i)).sub (h₂ e)).sub (h₂ (Y i))).div_const _

private lemma couplings_diff {U : Set ℂ} {g m a₄ a₂ : ℂ → ℂ} (p q r s t : ℂ)
    (hg : DifferentiableOn ℂ g U) (hm : DifferentiableOn ℂ m U)
    (h₄ : DifferentiableOn ℂ a₄ U) (h₂ : DifferentiableOn ℂ a₂ U) :
    DifferentiableOn ℂ (fun z =>
      (p*g z - r*(p*g z)^2 - p*a₄ z, q*m z - s*(p*g z)^2 - q*a₂ z - t*(p*a₄ z))) U := by
  fun_prop

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {n σ : ℕ} {hσ : 2 ≤ σ}

include hr hB hF in
theorem line_readout (hn' : 9 ≤ n) (hσ' : 4 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ {L : ℕ} (ho : Odd L) {ε d c A η : ℝ}
      (he : ε ∈ Ioc (0:ℝ) (1/5)), 0 < d → 0 < c →
    ∀ (k : ℕ) (u v : Input σ hσ) {U : Set ℂ}, IsOpen U →
      (∀ z ∈ U, InBox n L k A κ ε c d η (u.line v z)) →
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let out := fun z => meshStep F (power ε) ho k μ (u.line v z)
    (∀ b : ℝ, ∀ X, IsPoly L 0 X → ∀ j, DifferentiableOn ℂ (fun z => probes (u.line v z) μ b X j) U) ∧
    AnalyticOnNhd ℂ (fun z => (out z).g) U ∧ AnalyticOnNhd ℂ (fun z => (out z).m) U := by
  obtain ⟨κ₀,hκ₀,ht⟩ := taylor_fluctuation hs hr hB hF hn n σ hσ' hu
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hk L ho ε d c A η he hd hc k u v U hU hbox μ out
  have ht' := (ht κ hk κ ⟨hk.1,le_rfl⟩).choose_spec.2 L ε ho.pos he k 0
  have hh : 0 < activityRadius c d := mul_pos hc (Real.rpow_pos_of_pos hd _)
  have hprobe (b : ℝ) (X : Finset Blk) (hx : IsPoly L 0 X) (j : Fin 6) :
      DifferentiableOn ℂ (fun z => probes (u.line v z) μ b X j) U := by
    refine probe_diff hn' μ u v hU ?_ b j
    intro z hz
    have hinput := hbox z hz
    obtain ⟨R,hR⟩ := hinput.2.2.2.1 X hx
    have hf : BMS.Order.fieldNorm n (activityRadius c d) κ R ≠ ⊤ := by
      rw [hR]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((le_polymerNorm ho.pos le_rfl hx _).trans hinput.2.2.2.2.1)
    have hzero : BMS.Order.zeroFieldNorm n (referenceRadius L ε) R ≠ ⊤ := by
      rw [hR]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((le_polymerNorm ho.pos le_rfl hx _).trans hinput.2.2.2.2.2)
    have hav := ht' X hx R _ hh
      (ENNReal.add_ne_top.mpr ⟨hzero, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf⟩)
    rw [← hR]
    exact ⟨hav.1,hav.2.1⟩
  refine ⟨hprobe,?_⟩
  let a := fun z => probes (u.line v z) μ (ct F ε L k)
  have hsum (j : Fin 6) : DifferentiableOn ℂ (fun z => ∑ X ∈ sm L FSp.Δ₀, a z X j) U :=
    DifferentiableOn.fun_sum fun X hx => hprobe _ X ((mem_sm_iff ho.pos).mp hx).1 j
  have hgm : DifferentiableOn ℂ (fun z => ((out z).g,(out z).m)) U := by
    have heq (z) : ((out z).g,(out z).m) =
        meshCouplings F (power ε) L k (u.g+z*v.g) (u.m+z*v.m) (a z) := by
      simp only [out, meshStep, dimension, a, ct, cov, Input.line]
    rw [funext heq]
    unfold meshCouplings
    exact couplings_diff _ _ _ _ _ (g := fun z => u.g+z*v.g) (m := fun z => u.m+z*v.m)
      (by fun_prop) (by fun_prop) (hsum 0) (hsum 1)
  exact ⟨hgm.fst.analyticOnNhd hU, hgm.snd.analyticOnNhd hU⟩

end ConformalQFT.Lattice.Mesh.Contour
