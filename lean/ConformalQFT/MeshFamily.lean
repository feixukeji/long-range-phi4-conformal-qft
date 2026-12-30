import ConformalQFT.MeshOccupation

/-! Directional derivatives after averaging a compatible family, with
the cost of each occupied block assigned to exactly one activity. -/
namespace ConformalQFT.Lattice.Mesh.Occupation
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Polymer Reblock Extraction Cluster ActBound Joint
open BMS.Order.Fluct BMS.Order.Interpolation
open scoped ENNReal ContDiff SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {σ n L M : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {S : Finset Label}
    {ε h r κ κ' c b A J d t : ℝ} {g m : ℂ} {star : Bool}
    {U : ∀ X, BMS.Order.DoubleActivity n σ hσ X} {V : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l}}
    {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)

include hr hB hF in
theorem term_bound (hσ' : 4 ≤ σ) (hu : σ ≤ 10)
    (hk : κ ∈ Set.Ioc 0 (family_bound hs hr hB hF hn (hσ := hσ) hσ' hu).choose)
    (hk' : κ' ∈ Set.Ioc 0 κ) (ho : Odd L) (hM : Odd M) (hl : 180 ≤ L)
    (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (k : ℕ) (hL : (L:ℝ)^ε ≤ 2)
    (W : Width n J d b r t) (hh : 0 < h)
    (hm : (L:ℝ)^2 * (A*d^(2-1/6:ℝ)) ≤ d) (hgm : InCouplingRange A d (1/6) g m)
    (hc : |c| ≤ J) (H : Admissible L h κ (fluctuationStrength L ε κ') U V)
    (hz : IsPoly L 1 Z) (hi : S ∈ BMS.Order.Fluct.index L Z)
    (hf : ∀ i, bound star r κ (fluctuationStrength L ε κ') U V i ≠ ⊤) :
    let α := fluctuationStrength L ε κ'
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let f := term M ho ε μ g m c U V Z S
    let a := fun X => (kSize star r κ α U X).toReal
    let u := (pSize star r κ α V).toReal
    ContDiff ℝ n f ∧ ∀ φ, BMS.Order.fieldJet n r f (evalAt star φ) ≤ (n+1:ℝ≥0∞) *
      ENNReal.ofReal ((2:ℝ)^Z.card * (if Ok (Tch L) S then ∏ i ∈ S, Joint.weight a u i else 0)) *
      ENNReal.ofReal (target star κ φ) := by
  intro α μ f a u
  by_cases hok : Ok (Tch L) S
  swap
  · have h0 : f = fun _ => 0 := by funext φ; simp only [f,term,wgt,if_neg hok]
    rw [h0]
    exact ⟨contDiff_const,fun φ => by rw [QEstimate.jet_zero]; exact zero_le⟩
  have hS : supp (cl (up (L := L))) S = Z := (mem_filter.mp hi).2
  have hup : ∀ x ∈ occ S, up (L := L) x ∈ Z := fun _ h => hS ▸ mem_supp_cl h
  obtain ⟨hsm,hj⟩ := (family_bound hs hr hB hF hn (hσ := hσ) hσ' hu).choose_spec.2
    κ hk κ' hk' L ho hl ε he k n star h r hh W.hp U V H hz hS hok hf hup
  obtain ⟨hv,hv'⟩ := unused_bound (hσ := hσ) (Z := Z) ho hM hσ' he hL W hm hgm hc (occ S)
  unfold f
  rw [term_eq ho hM hz hS hok,if_pos hok]
  refine ⟨hsm.mul hv,fun φ => (BMS.Order.Fluct.jet_mul W.hp.le hsm hv _).trans
    ((mul_le_mul (hj φ) (hv' _) zero_le zero_le).trans_eq ?_)⟩
  have ha : (fun X => ENNReal.ofReal (a X)) = kSize star r κ α U :=
    funext fun X => ENNReal.ofReal_toReal (hf (.inl X))
  have hd : ENNReal.ofReal u = pSize star r κ α V := ENNReal.ofReal_toReal (hf (.inr FSp.Δ₀))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,
    prod_weight ho.pos hok (show ∀ X, 0 ≤ a X from fun _ => ENNReal.toReal_nonneg)
      (show 0 ≤ u from ENNReal.toReal_nonneg),ha,hd]
  unfold bound
  have rearrange (a b c d e : ℝ≥0∞) : a*(b*c)*d*e = a*(e*(b*c))*d := by ac_rfl
  exact rearrange ..

end
end ConformalQFT.Lattice.Mesh.Occupation
