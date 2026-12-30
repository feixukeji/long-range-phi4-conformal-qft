import ConformalQFT.BridgeLawLocal

/-! Lift a complete colour class before applying the whole-space
regulator estimate. The 27 classes cost one factor of 27 in strength. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Adj observe liftedRegion Lift localRing Mode lower rep colour colour_eq parent
  reduce_rep lower_inj measurable_observe)
open private ConformalQFT.Lattice.Mesh.Quotient.colours from ConformalQFT.TwistedRegulator
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

variable {K ε : ℝ} {L a : ℕ} {d : CovarianceData K 6 L ε}

lemma whole_bound (M : FluctuationLaw d) {κ κ' K₀ Kv C A c G b : ℝ}
    (H : LocalEstimates K K₀ Kv C A κ κ' c (1/8) G 6 L (by decide) ε b 0 d M)
    (r : Mode) (ψ : Sm) (Y : Finset Blk) (hy : ∀ x ∈ Y, x.lev = 0) :
    let α := fluctuationStrength L ε κ'
    let f := fun ζ => ∏ x ∈ Y, r.reg 6 κ α ψ ζ x
    Integrable f M.P ∧ (∫ ζ, f ζ ∂M.P) ≤ 2 ^ Y.card * ∏ x ∈ Y, r.cost 6 κ ψ x := by
  obtain ⟨h₁,h₂,h₃,b₁,b₂,b₃⟩ := H.regulator Y 0 hy (restrictSmooth 6 (by decide) Y ψ)
  cases r with
  | large =>
    simp only [← map_add,largeReg_restrictSmooth] at h₁ b₁
    exact ⟨h₁,b₁⟩
  | fluct =>
    simp only [Volume.fluct_prod] at h₂ b₂
    simp only [Mode.cost,prod_const_one,mul_one]
    exact ⟨h₂,b₂⟩
  | joint =>
    simp only [jointReg,← map_add,Volume.fluct_prod,largeReg_restrictSmooth,
      ← prod_mul_distrib] at h₃ b₃
    exact ⟨h₃,b₃⟩

lemma lifted_integral (M : FluctuationLaw d) {γ : Measure Sm} (ho : Odd L) (ha : 3 ≤ a)
    (h : Periodic d.Γ ((a:ℝ)*L) γ) {X : Finset (Volume.Site a)}
    {f : Volume.Site a → Volume.Grid} (hx : Lift X f)
    {F : Sm → ℝ} (hm : Measurable[MeasurableSpace.comap
      (observe (liftedRegion L X f)) inferInstance] F) :
    (Integrable F γ ↔ Integrable F M.P) ∧ (∫ ζ, F ζ ∂γ) = ∫ ζ, F ζ ∂M.P := by
  obtain ⟨G,hG,rfl⟩ := hm.exists_eq_measurable_comp
  have he := periodic_lift M ho.pos ha h hx
  constructor
  · rw [← integrable_map_measure hG.aestronglyMeasurable (measurable_observe _).aemeasurable,he,
      integrable_map_measure hG.aestronglyMeasurable (measurable_observe _).aemeasurable]
  simp only [Function.comp_apply]
  rw [← integral_map (measurable_observe _).aemeasurable hG.aestronglyMeasurable,he,
    integral_map (measurable_observe _).aemeasurable hG.aestronglyMeasurable]

theorem periodic_regulator [NeZero a] [NeZero L] (M : FluctuationLaw d) {γ : Measure Sm}
    (ho : Odd L) (ha : 3 ≤ a) (h : Periodic d.Γ ((a:ℝ)*L) γ)
    {κ κ' K₀ Kv C A c G b : ℝ}
    (H : LocalEstimates K K₀ Kv C A (27*κ) (27*κ') c (1/8) G 6 L (by decide) ε b 0 d M)
    (r : Mode) (ψ : Sm) (X : Finset (Volume.Site (a*L))) :
    let α := fluctuationStrength L ε κ'
    let f := fun ζ => ∏ x ∈ X, r.reg 6 κ α ψ ζ (lower L rep x)
    Integrable f γ ∧ (∫ ζ, f ζ ∂γ) ≤ 2 ^ X.card * ∏ x ∈ X, r.cost 6 κ ψ (lower L rep x) := by
  intro α f
  let U := fun x ζ => r.reg 6 κ α ψ ζ (lower L (rep (a := a)) x)
  let B := fun x => 2*r.cost 6 κ ψ (lower L (rep (a := a)) x)
  have hm (x) : Measurable (U x) := r.meas _ _ _ _ (u := id) (fun _ _ => ev_meas_at _)
  rw [show 2 ^ X.card * ∏ x ∈ X, r.cost 6 κ ψ (lower L rep x) = ∏ x ∈ X, B x by
    simp only [B,prod_mul_distrib,prod_const]]
  refine ConformalQFT.Lattice.Mesh.Quotient.colours γ X (colour ∘ parent a L) U B
    (fun _ _ => (r.reg_pos ..).le) (fun _ => mul_pos zero_lt_two (r.cost_pos ..)) hm ?_
  intro t Y F
  let T := Y.image (parent a L)
  have hT (i) (hi : i ∈ T) : colour i = t := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have hx : Lift T rep := by
    refine ⟨fun _ _ => reduce_rep _,?_⟩
    intro i hi j hj ht
    rw [colour_eq ((hT i hi).trans (hT j hj).symm) ht]
    exact ConformalPhi4.Lattice.touch_refl _
  have hg : Measurable[MeasurableSpace.comap (observe (liftedRegion L T rep)) inferInstance] F :=
    r.local_prod 6 κ α ψ Y fun _ hy _ h' =>
      Volume.inside_child ho (mem_image_of_mem (parent a L) hy) h'
  let Z := Y.image (lower L (rep (a := a)))
  have hu : ∀ x ∈ Z, x.lev = 0 := by
    intro x h'; obtain ⟨_,_,rfl⟩ := mem_image.mp h'; rfl
  have hi : Function.Injective (lower L (rep (a := a))) := lower_inj reduce_rep
  have hb := whole_bound M H r ψ Z hu
  have e : fluctuationStrength L ε (27*κ') = 27*α := mul_assoc ..
  simp only [e,Z,card_image_of_injective _ hi,prod_image hi.injOn] at hb
  have heq (ζ) : F ζ ^ (27:ℕ) = ∏ x ∈ Y, r.reg 6 (27*κ) (27*α) ψ ζ (lower L rep x) := by
    unfold F U
    rw [← prod_pow]
    exact prod_congr rfl fun _ _ => r.reg_pow ..
  have ht := lifted_integral M ho ha h hx (hg.pow_const (27:ℕ))
  rw [ht.1,ht.2]
  simp_rw [heq]
  refine ⟨hb.1,hb.2.trans ?_⟩
  simp only [B,prod_mul_distrib,mul_pow,prod_const,← prod_pow]
  refine mul_le_mul (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) ?_
    (prod_nonneg fun _ _ => (r.cost_pos ..).le) (by positivity)
  exact le_of_eq (prod_congr rfl fun _ _ => (r.cost_pow ..).symm)

end
end ConformalQFT.Lattice.Bridge
