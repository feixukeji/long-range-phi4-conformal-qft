import ConformalQFT.TwistedLocal
import ConformalQFT.MeshAverage
import ConformalPhi4.Volume.ScaleReg

/-! The three uniform regulator estimates on the twisted quotient.
Each of the 27 colour classes admits one simultaneous lift. Hölder
therefore only costs a fixed increase of the regulator parameter. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Mode Colour colour colour_eq holder27 Lift rep reduce_rep lower lower_inj parent
  observe liftedRegion)
open scoped SchwartzMap Real FourierTransform
open private strength_eq from ConformalQFT.MeshAverage
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
set_option Elab.async false

private lemma colours {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Finset I) (p : I → Colour) (f : I → Ω → ℝ) (b : I → ℝ)
    (hp : ∀ i ζ, 0 ≤ f i ζ) (hb : ∀ i, 0 < b i)
    (hm : ∀ i, Measurable (f i))
    (h : ∀ c : Colour, let Y := X.filter fun i => p i = c
      let G := fun ζ => ∏ i ∈ Y, f i ζ
      Integrable (fun ζ => G ζ ^ (27:ℕ)) μ ∧
      (∫ ζ, G ζ ^ (27:ℕ) ∂μ) ≤ (∏ i ∈ Y, b i) ^ (27:ℕ)) :
    Integrable (fun ζ => ∏ i ∈ X, f i ζ) μ ∧ (∫ ζ, ∏ i ∈ X, f i ζ ∂μ) ≤ ∏ i ∈ X, b i := by
  let Y := fun c => X.filter fun i => p i = c
  let B := fun c => ∏ i ∈ Y c, b i
  let G := fun c ζ => ∏ i ∈ Y c, f i ζ
  let F := fun c ζ => G c ζ / B c
  have hB c : 0 < B c := prod_pos fun i _ => hb i
  have hF c ζ : 0 ≤ F c ζ := div_nonneg (prod_nonneg fun i _ => hp i ζ) (hB c).le
  have hm' c : Measurable (F c) :=
    (Finset.measurable_prod (Y c) (fun i _ => hm i)).div_const _
  have hi c : Integrable (fun ζ => F c ζ ^ (27:ℕ)) μ := by
    simp only [F,div_pow]
    exact (h c).1.div_const _
  have he c : (∫ ζ, F c ζ ^ (27:ℕ) ∂μ) ≤ 1 := by
    simp only [F,div_pow,integral_div]
    exact div_le_one_of_le₀ (h c).2 (pow_nonneg (hB c).le _)
  obtain ⟨h₁,h₂⟩ := holder27 μ F hF hm' hi he
  have heq (ζ) : (∏ i ∈ X, f i ζ) = (∏ c, F c ζ) * ∏ i ∈ X, b i := by
    unfold F G B Y
    rw [prod_div_distrib,prod_fiberwise,prod_fiberwise,div_mul_cancel₀ _ (prod_pos
      (fun i _ => hb i)).ne']
  simp_rw [heq]
  rw [integral_mul_const]
  exact ⟨h₁.mul_const _,mul_le_of_le_one_left (prod_pos (fun i _ => hb i)).le h₂⟩

variable {a L : ℕ} [NeZero a] [NeZero L] {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ κ' : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (ha : Odd a) (ho : Odd L)
    (hl : 43 ≤ L) (hsize : 3 ≤ a)

omit [NeZero L] [NeZero a] in
lemma full_regulator (k : ℕ) (hk : κ ∈ Set.Ioc 0
    (mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose)
    (hk' : κ' ∈ Set.Ioc 0 κ) (r : Mode) (ψ : Sm) (Y : Finset Blk)
    (hy : ∀ x ∈ Y, x.lev = 0) :
    let α := fluctuationStrength L ε κ'
    let P := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let f := fun ζ => ∏ x ∈ Y, r.reg 6 κ α ψ ζ x
    Integrable f P ∧ (∫ ζ, f ζ ∂P) ≤ 2 ^ Y.card * ∏ x ∈ Y, r.cost 6 κ ψ x := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  obtain ⟨h₁,h₂,h₃,b₁,b₂,b₃⟩ := (mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6)
    (by decide)).choose_spec.2 _ (power_interval he) L hL k 0 Y hy κ hk κ' hk'
      (restrictSmooth 6 (by decide) Y ψ)
  simp only [strength_eq]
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

include he hl hsize in
theorem box_regulator (k : ℕ) (hk : 27*κ ∈ Set.Ioc 0
    (mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose)
    (hk' : κ' ∈ Set.Ioc 0 κ) (r : Mode) (ψ : Sm) (X : Finset (Volume.Site (a*L))) :
    let α := fluctuationStrength L ε κ'
    let γ := boxNoise hs F (power ε) ha ho k
    let f := fun ζ => ∏ x ∈ X, r.reg 6 κ α ψ ζ (lower L rep x)
    Integrable f γ ∧ (∫ ζ, f ζ ∂γ) ≤ 2 ^ X.card * ∏ x ∈ X, r.cost 6 κ ψ (lower L rep x) := by
  intro α γ f
  have hp : 0 < κ' := hk'.1
  let A := fun x ζ => r.reg 6 κ α ψ ζ (lower L (rep (a := a)) x)
  let b := fun x => 2*r.cost 6 κ ψ (lower L (rep (a := a)) x)
  have hm (x) : Measurable (A x) := r.meas _ _ _ _ (u := id) (fun _ _ => ev_meas_at _)
  rw [show 2 ^ X.card * ∏ x ∈ X, r.cost 6 κ ψ (lower L rep x) = ∏ x ∈ X, b x by
    simp only [b,prod_mul_distrib,prod_const]]
  refine colours γ X (colour ∘ parent a L) A b (fun _ _ => (r.reg_pos ..).le)
    (fun _ => mul_pos zero_lt_two (r.cost_pos ..)) hm ?_
  intro c Y G
  let T := Y.image (parent a L)
  have hT (i) (hi : i ∈ T) : colour i = c := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have hx : Lift T rep := by
    refine ⟨fun _ _ => reduce_rep _,?_⟩
    intro i hi j hj ht
    rw [colour_eq ((hT i hi).trans (hT j hj).symm) ht]
    exact ConformalPhi4.Lattice.touch_refl _
  have hg : Measurable[MeasurableSpace.comap (observe (liftedRegion L T rep)) inferInstance] G :=
    r.local_prod 6 κ α ψ Y fun _ hy _ h =>
      Volume.inside_child ho (mem_image_of_mem (parent a L) hy) h
  let U := Y.image (lower L (rep (a := a)))
  have hu : ∀ x ∈ U, x.lev = 0 := by
    intro x h; obtain ⟨_,_,rfl⟩ := mem_image.mp h; rfl
  have hi : Function.Injective (lower L (rep (a := a))) := lower_inj reduce_rep
  have h := full_regulator hs hr hB hF hn he ho k hk
    (κ' := 27*κ') ⟨by positivity,mul_le_mul_of_nonneg_left hk'.2 (by norm_num)⟩ r ψ U hu
  have e : fluctuationStrength L ε (27*κ') = 27*α := mul_assoc ..
  simp only [e,U,card_image_of_injective _ hi,prod_image hi.injOn] at h
  have heq (ζ) : G ζ ^ (27:ℕ) = ∏ x ∈ Y, r.reg 6 (27*κ) (27*α) ψ ζ (lower L rep x) := by
    unfold G A
    rw [← prod_pow]
    exact prod_congr rfl fun _ _ => r.reg_pow ..
  have ht := box_integral hs hB hF hn (power_interval he) ha ho hl hsize k hx (hg.pow_const (27:ℕ))
  rw [ht.1,ht.2]
  simp_rw [heq]
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [b,prod_mul_distrib,mul_pow,prod_const,← prod_pow]
  refine mul_le_mul (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) ?_
    (prod_nonneg fun _ _ => (r.cost_pos ..).le) (by positivity)
  exact le_of_eq (prod_congr rfl fun _ _ => (r.cost_pow ..).symm)

end
end ConformalQFT.Lattice.Mesh.Quotient
