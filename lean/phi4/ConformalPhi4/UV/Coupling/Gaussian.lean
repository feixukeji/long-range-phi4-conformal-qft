import ConformalPhi4.UV.Coupling.Field

/-! 整个卷积场的有限维分布和双重外源公式。 -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS BMS.FluctuationLaw Volume Ward1 Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {s : ℝ} {K ε : ℝ} {σ L : ℕ} {A : CovarianceData K σ L ε}

lemma source_linear {ι : Type*} (S : Finset ι) (j : ι → E3 → ℝ)
    (hj : ∀ i, BC (j i)) (r : ι → ℝ) :
    ∃ f, BC f ∧ ∀ φ, ∑ i ∈ S, r i * smearSource (j i) φ = smearSource f φ := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,⟨measurable_const,⟨0,fun _ => le_of_eq abs_zero⟩,0,fun _ _ => rfl⟩,?_⟩
    intro φ; simp [smearSource]
  | insert i S hi ih =>
    obtain ⟨f,hf,he⟩ := ih
    have h := (hj i).const_mul (r i)
    refine ⟨_,h.add hf,fun φ => ?_⟩
    rw [sum_insert hi,he,smearSource,smearSource,smearSource,← integral_const_mul,
      ← integral_add (by simpa only [mul_assoc] using (h.mul_cont (sm_cont φ)).integrable)
        (hf.mul_cont (sm_cont φ)).integrable]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp; ring)

theorem smooth_gaussian (D : CD) (hs : 0 < s) (M : FluctuationLaw A) :
    IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x) (M.P.map (smooth D s)) := by
  refine ⟨fun I => ⟨?_⟩⟩
  have hev : Measurable (fun φ : Sm => I.restrict (φ : E3 → ℝ)) :=
    measurable_pi_lambda _ fun x => ev_meas_at x
  rw [Measure.map_map hev (smooth_meas _ _)]
  refine isGaussian_of_map_eq_gaussianReal fun l => ?_
  let r (i : I) := l (Pi.single i 1)
  obtain ⟨f,hf,he⟩ := source_linear univ (fun i : I => kernel D s i.val)
    (fun i => kernel_bc D hs i.val) r
  rw [Measure.map_map l.continuous.measurable (hev.comp (smooth_meas _ _))]
  have hg := (M.smearSource_gaussian hf).1
  refine ⟨_,_,Eq.trans (Measure.map_congr (ae_of_all _ fun φ => ?_)) hg.map_eq_gaussianReal⟩
  change l (I.restrict (smooth D s φ : E3 → ℝ)) = smearSource f φ
  rw [← he,← ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => ℝ)
    l (I.restrict (smooth D s φ : E3 → ℝ))]
  refine sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,Finset.restrict_def,r]
  rw [show Pi.single i ((smooth D s φ : E3 → ℝ) i.val) =
    ((smooth D s φ : E3 → ℝ) i.val) • (Pi.single i 1 : I → ℝ) by
      funext j; by_cases hj : j = i <;> simp [hj],
    map_smul,smul_eq_mul,source_eq D hs,mul_comm]

lemma double_source (M : FluctuationLaw A) {f g : E3 → ℝ} (hf : BC f) (hg : BC g) :
    ∫ ζ, smearSource f ζ * smearSource g ζ ∂M.P =
      ∫ x, f x * ∫ y, g y * (A.Γ : E3 → ℝ) (x-y) := by
  have := M.probability
  obtain ⟨hh,hz,_⟩ := M.smearSource_gaussian hg
  have ha : UM M.P (fun ζ _ => smearSource g ζ) :=
    UM.gauss ((smearSource_measurable hg).comp measurable_fst) (fun _ => hh) (fun _ => hz)
      (c := ∫ ζ, (smearSource g ζ)^2 ∂M.P) (fun _ => le_rfl)
  have he := (M.field_um.mul ha).swap hf
  simp only [M.source_cov hg] at he
  refine Eq.trans ?_ he
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  change smearSource f ζ * smearSource g ζ = ∫ x, f x * ((ζ : E3 → ℝ) x * smearSource g ζ)
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  rfl

lemma smooth_cov (D : CD) (hs : 0 < s) (M : FluctuationLaw A) (x y : E3) :
    ∫ φ : Sm, (φ : E3 → ℝ) x * (φ : E3 → ℝ) y ∂M.P.map (smooth D s) =
      ∫ u, (D.ρ : E3 → ℝ) u * ∫ v, (D.ρ : E3 → ℝ) v *
        (A.Γ : E3 → ℝ) (x-s • u - (y-s • v)) := by
  have hm : Measurable (fun φ : Sm => (φ : E3 → ℝ) x * (φ : E3 → ℝ) y) :=
    (ev_meas_at x).mul (ev_meas_at y)
  rw [integral_map (smooth_meas _ _).aemeasurable hm.aestronglyMeasurable]
  simp only [source_eq D hs]
  rw [double_source M (kernel_bc D hs x) (kernel_bc D hs y),
    kernel_integral D hs x (fun x => ∫ y', kernel D s y y' * (A.Γ : E3 → ℝ) (x-y'))]
  refine integral_congr_ae (ae_of_all _ fun u => congrArg (_ * ·) ?_)
  exact kernel_integral D hs y (fun z => (A.Γ : E3 → ℝ) (x-s • u - z))

end
end ConformalPhi4.Flow.FC.UV.Coupling
