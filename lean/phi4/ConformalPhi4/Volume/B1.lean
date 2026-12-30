import ConformalPhi4.Volume.Regulators

/-! The three B1 estimates for all subsets, with periodic noise.
Only one coarse fibre is lifted at a time. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {a L : ℕ} [NeZero a] [NeZero L] {X : Finset (Site a)} {f : Site a → Grid}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}

omit [NeZero a] [NeZero P.L] in
theorem Lift.real_integral (hx : Lift X f) (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (hg : ShellLaw D (scalingDimension ε) a P.L γ)
    {F : Sm → ℝ} (hm : Measurable[MeasurableSpace.comap
      (observe (liftedRegion P.L X f)) inferInstance] F) (hi : Integrable F A.J.M.P) :
    Integrable F γ ∧ (∫ ζ, F ζ ∂γ) = ∫ ζ, F ζ ∂A.J.M.P := by
  obtain ⟨G,hG,rfl⟩ := hm.exists_eq_measurable_comp
  have h := hx.law A ha hg
  constructor
  · rw [← integrable_map_measure hG.aestronglyMeasurable (measurable_observe _).aemeasurable,h,
      integrable_map_measure hG.aestronglyMeasurable (measurable_observe _).aemeasurable]
    exact hi
  simp only [Function.comp_apply]
  rw [← integral_map (measurable_observe _).aemeasurable hG.aestronglyMeasurable,h,
    integral_map (measurable_observe _).aemeasurable hG.aestronglyMeasurable]

omit [NeZero a] [NeZero L] in
lemma Mode.local_prod {S : Set R3} (r : Mode) (σ : ℕ) (κ α : ℝ) (ψ : Sm)
    (Y : Finset (Site (a*L))) (hs : ∀ i ∈ Y, ∀ y ∈ cb (lower L f i), euclid y ∈ S) :
    Measurable[MeasurableSpace.comap (observe S) inferInstance]
      fun ζ => ∏ i ∈ Y, r.reg σ κ α ψ ζ (lower L f i) := by
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe S) inferInstance
  have hm : Measurable (observe S) := Measurable.of_comap_le le_rfl
  refine Finset.measurable_prod _ fun i hi => r.meas σ κ α ψ (u := id) ?_
  exact fun y hy => (measurable_pi_apply
    (⟨euclid y,hs _ hi y (cubeInterior_subset_cb _ hy)⟩ : S)).comp hm

omit [NeZero L] in
lemma fibre_inside (ho : Odd L) {i : Site a} {x : Site (a*L)} (hx : parent a L x = i)
    {y : E3} (hy : y ∈ cb (lower L rep x)) :
    euclid y ∈ liftedRegion L {i} rep ∧ euclid y ∈ region L {i} := by
  have h := inside_child ho (X := {i}) (mem_singleton.mpr hx) hy
  refine ⟨h,?_⟩
  obtain ⟨z,hz,he⟩ := h
  exact ⟨rep z,by rwa [reduce_rep],he⟩

variable {κ κ' : ℝ} (ha : 3 ≤ a) (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (27*κ) (27*κ')) (r : Mode) (ψ : Sm)
include ha law H

theorem fibre_B1 (i : Site a) (Y : Finset (Site (a*P.L)))
    (hy : ∀ x ∈ Y, parent a P.L x = i) :
    let α := fluctuationStrength P.L ε κ'
    let F := fun ζ => ∏ x ∈ Y, r.reg 6 κ α ψ ζ (lower P.L rep x)
    Integrable (fun ζ => F ζ ^ (27:ℕ)) γ ∧
      (∫ ζ, F ζ ^ (27:ℕ) ∂γ) ≤ (∏ x ∈ Y, 2 * r.cost 6 κ ψ (lower P.L rep x)) ^ (27:ℕ) := by
  intro α F
  let U := Y.image (lower P.L rep)
  have hh : Lift {i} rep := by
    refine ⟨fun _ _ => reduce_rep _,?_⟩
    intro x hx y hy' _
    rw [mem_singleton.mp hx,mem_singleton.mp hy']
    exact ConformalPhi4.Lattice.touch_refl _
  have hf : Measurable[MeasurableSpace.comap (observe (liftedRegion P.L {i} rep)) inferInstance] F :=
    r.local_prod 6 κ α ψ Y (fun x hx _ hy' => (fibre_inside P.odd (hy x hx) hy').1)
  have ht : ∀ x ∈ U, x.lev = 0 := by
    intro x hx; obtain ⟨z,_,rfl⟩ := mem_image.mp hx; rfl
  have h := H.bound r ψ U ht
  have hin : Function.Injective (lower P.L (rep (a := a))) := lower_inj reduce_rep
  have he : fluctuationStrength P.L ε (27*κ') = 27*α := mul_assoc _ _ _
  dsimp only [U] at h
  rw [he,card_image_of_injective _ hin,prod_image hin.injOn] at h
  have he' (ζ) : F ζ ^ (27:ℕ) = ∏ x ∈ U, r.reg 6 (27*κ) (27*α) ψ ζ x := by
    rw [show U = Y.image (lower P.L rep) from rfl,prod_image hin.injOn]
    unfold F
    rw [← prod_pow]
    exact prod_congr rfl fun _ _ => r.reg_pow ..
  have hi : Integrable (fun ζ => F ζ ^ (27:ℕ)) A.J.M.P := by
    simp_rw [he']; exact h.1
  obtain ⟨hi',heq⟩ := hh.real_integral A ha law (hf.pow_const (27:ℕ)) hi
  refine ⟨hi',?_⟩
  rw [heq]
  simp_rw [he']
  refine h.2.trans ?_
  rw [prod_mul_distrib,mul_pow,prod_const,← prod_pow]
  refine mul_le_mul (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) ?_
    (prod_nonneg (fun _ _ => (r.cost_pos ..).le)) (by positivity)
  exact le_of_eq (prod_congr rfl fun _ _ => (r.cost_pow ..).symm)

/-- B1 for shifted, fluctuation and joint regulators, indexed by Mode.
No factor on the right depends on the volume except through the support. -/
theorem periodic_B1 (X : Finset (Site (a*P.L))) :
    let α := fluctuationStrength P.L ε κ'
    let F := fun ζ => ∏ x ∈ X, r.reg 6 κ α ψ ζ (lower P.L rep x)
    Integrable F γ ∧ (∫ ζ, F ζ ∂γ) ≤
      2 ^ X.card * ∏ x ∈ X, r.cost 6 κ ψ (lower P.L rep x) := by
  intro α F
  let Y := fun i => X.filter (fun x => parent a P.L x = i)
  let u := fun i ζ => ∏ x ∈ Y i, r.reg 6 κ α ψ ζ (lower P.L rep x)
  let b := fun i => ∏ x ∈ Y i, 2 * r.cost 6 κ ψ (lower P.L rep x)
  have hm (i) : LocalReal P.L {i} (u i) :=
    r.local_prod 6 κ α ψ (Y i) (fun x hx _ hy => (fibre_inside P.odd (mem_filter.mp hx).2 hy).2)
  have hb (i) := fibre_B1 ha law H r ψ i (Y i) (fun _ hx => (mem_filter.mp hx).2)
  have h := colour_bound ha P.odd.pos law u hm
    (fun _ _ => prod_nonneg fun _ _ => (r.reg_pos ..).le)
    b (fun _ => prod_pos fun _ _ => mul_pos (by norm_num) (r.cost_pos ..))
    (fun i => (hb i).1) (fun i => (hb i).2)
  simp only [u,b,Y,prod_fiberwise] at h
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [prod_mul_distrib,prod_const]

end
end ConformalPhi4.Volume
