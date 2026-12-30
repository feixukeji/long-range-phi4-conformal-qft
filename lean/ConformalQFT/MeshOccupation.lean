import ConformalQFT.MeshWeights
import ConformalQFT.MeshContourP
import ConformalPhi4.BMS.Fluctuation
import ConformalPhi4.BMS.ContoursData

/-! One compatible family in the reblocking sum. It has a continuous
Gaussian average on its occupied region and a mesh potential on the
complement, with the same coarse field in both factors. -/
namespace ConformalQFT.Lattice.Mesh.Occupation
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Polymer Reblock Extraction Cluster ActBound Joint
open BMS.Order.Fluct BMS.Order.Interpolation
open scoped ENNReal ContDiff SchwartzMap Real FourierTransform
open private finite_stable sample_maps sample_mass sample_action sample_quartic
  from ConformalQFT.MeshStability
open private quartic_nonneg from ConformalQFT.MeshPointwise
open private strength_eq from ConformalQFT.MeshAverage
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {σ n L M : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {S : Finset Label}
    {ε h r κ κ' α c b A J d t : ℝ} {g m : ℂ} {μ : Measure Sm}
    {U : ∀ X, BMS.Order.DoubleActivity n σ hσ X} {V : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l}}

def term (M : ℕ) (ho : Odd L) (ε : ℝ) (μ : Measure Sm) (g m : ℂ) (c : ℝ)
    (U : ∀ X, BMS.Order.DoubleActivity n σ hσ X) (V : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l})
    (Z : Finset Blk) (S : Finset Label) (φ : BMS.Field σ hσ Z) :=
  let Δ := scalingDimension ε
  let ct := (L:ℝ)^(-(2*Δ))*c
  wgt (up (L := L)) (Tch L) (kids L (nb Z)) (fun a : Sm → ℂ => ∫ ζ, a ζ ∂μ)
    (Step.omitted M ho Δ g m ct φ)
    (fun X ζ => if hu : ∀ x ∈ X, up (L := L) x ∈ Z then
      U X (restrictSmooth σ hσ X ζ) (shrinkField ho Δ hu φ) else 0)
    (fun x ζ => if hx : up (L := L) x ∈ Z then
      V x (restrictSmooth σ hσ {x} ζ) (Step.pull ho Δ φ hx) else 0) S

def blocked (M : ℕ) (ho : Odd L) (ε : ℝ) (μ : Measure Sm) (g m : ℂ) (c : ℝ)
    (U : ∀ X, BMS.Order.DoubleActivity n σ hσ X) (V : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l})
    (Z : Finset Blk) (φ : BMS.Field σ hσ Z) :=
  if IsPoly L 1 Z then ∑ S ∈ BMS.Order.Fluct.index L Z, term M ho ε μ g m c U V Z S φ else 0

def unused (M L : ℕ) (ε : ℝ) (g m : ℂ) (c : ℝ) (X : Finset Blk) (φ : BMS.Field σ hσ Z) :=
  let Δ := scalingDimension ε
  Complex.exp (-meshPotential (M*L) (region M X) (scalePower L Δ 4*g) (scalePower L Δ 2*m) c φ)

lemma term_eq (ho : Odd L) (hM : Odd M) (hz : IsPoly L 1 Z)
    (he : supp (cl (up (L := L))) S = Z) (hc : Ok (Tch L) S) :
    term M ho ε μ g m c U V Z S = fun φ =>
      (∫ ζ, sample U V S ζ (shrinkField ho (scalingDimension ε)
        (fun _ h => he ▸ mem_supp_cl h) φ) ∂μ) * unused M L ε g m c (occ S) φ := by
  have hu : units (up (L := L)) (kids L (nb Z)) Z = kids L Z := by
    ext x
    rw [units,mem_filter,mem_kids ho (i := 0) (nb_lev hz.2),mem_kids ho (i := 0) hz.2]
    exact ⟨And.right,fun h => ⟨self_nb _ h,h⟩⟩
  have hx : ∀ x ∈ occ S, up (L := L) x ∈ Z := fun _ h => he ▸ mem_supp_cl h
  funext φ
  simp only [term,wgt,if_pos hc,he,hu,Pi.mul_apply,prod_apply]
  rw [Step.weight_uncovered ho hM _ _ _ _ φ hz.2 (fine_subset ho hz he)]
  refine congrArg (· * _) (integral_congr_ae (ae_of_all _ fun ζ => ?_))
  symm
  simp only [sample,pieces]
  conv_lhs => arg 1; rw [← toLeft_disjSum_toRight (u := S)]
  rw [prod_disjSum]
  refine congrArg₂ (· * ·) (prod_congr rfl fun X hi => ?_) (prod_congr rfl fun x hi => ?_)
  · have hX : X ⊆ occ S := subset_site (mem_toLeft.mp hi)
    have hh : site (.inl X) ⊆ occ S := hX
    rw [piece,dif_pos hh,dif_pos (show ∀ x ∈ X, up (L := L) x ∈ Z from fun x h => hx x (hX h))]
    rfl
  · have hX : x ∈ occ S := mem_union_right _ hi
    have hh : site (.inr x) ⊆ occ S := singleton_subset_iff.mpr hX
    rw [piece,dif_pos hh,dif_pos (hx x hX)]
    rfl

lemma unused_bound (ho : Odd L) (hM : Odd M) (hs : 4 ≤ σ) (hε : ε ∈ Set.Ioc (0:ℝ) (1/5))
    (hL : (L:ℝ)^ε ≤ 2) (W : Width n J d b r t)
    (hm : (L:ℝ)^2 * (A*d^(2-1/6:ℝ)) ≤ d) (hgm : InCouplingRange A d (1/6) g m)
    (hc : |c| ≤ J) (X : Finset Blk) :
    ContDiff ℝ n (unused (hσ := hσ) (Z := Z) M L ε g m c X) ∧
      ∀ φ : BMS.Field σ hσ Z, BMS.Order.fieldJet n r (unused M L ε g m c X) φ ≤ 2^Z.card := by
  let Δ := scalingDimension ε
  let g' := scalePower L Δ 4*g
  let m' := scalePower L Δ 2*m
  have h₄ : scalePower L Δ 4 = (↑((L:ℝ)^ε:ℝ):ℂ) := by
    simp only [scalePower,Δ,scalingDimension,Nat.cast_ofNat]
    congr 2; ring
  have h₂ : scalePower L Δ 2 = (↑((L:ℝ)^((3+ε)/2):ℝ):ℂ) := by
    simp only [scalePower,Δ,scalingDimension,Nat.cast_ofNat]
    congr 2; ring
  have hs' : d/2 ≤ g'.re ∧ ‖g'‖ ≤ 3*d ∧ ‖m'‖ ≤ d := by
    unfold g' m'
    rw [h₄,h₂]
    exact (BMS.Order.local_couplings ho.pos ⟨hε.1,by linarith [hε.2]⟩ hL W.dp hm hgm).2.2.2
  let Y := region M X
  obtain ⟨T,hT,he⟩ := sample_maps (hM.mul ho) hs (X := Z) (hσ := hσ) Y
  refine ⟨(contDiff_infty.mp (potential_smooth (hM.mul ho) hs Y g' m' c) n).neg.cexp,fun φ => ?_⟩
  have hmass := (sample_mass (hM.mul ho) Y Z).trans
    (Nat.cast_le.mpr (show active (M*L) Y Z ≤ Z.card from card_filter_le _ _))
  refine (finite_stable n (directionNorm σ hσ Z) T hT (by positivity) hmass W.big W.dp W.small
    hs'.1 hs'.2.1 hs'.2.2 hc W.hp W.hs φ (sample_action he g' m' c)
    (sample_quartic he φ)).trans ?_
  have hd := W.dp
  have hu : Real.exp (-(d/4)*quartic (M*L) Y φ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (quartic_nonneg _ _ _))
  refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hu)).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)

include hr hB hF in
theorem family_bound (hσ' : 4 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Set.Ioc 0 κ₀, ∀ κ' ∈ Set.Ioc 0 κ,
    ∀ (L : ℕ) (ho : Odd L), 180 ≤ L → ∀ (ε : ℝ) (he : ε ∈ Set.Ioc (0:ℝ) (1/5)),
    ∀ (k n : ℕ) (star : Bool) (h r : ℝ), 0 < h → 0 < r →
    ∀ (U : ∀ X, BMS.Order.DoubleActivity n σ hσ X)
      (V : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l}),
    let α := fluctuationStrength L ε κ'
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    Admissible L h κ α U V →
    ∀ {Z : Finset Blk}, IsPoly L 1 Z → ∀ {S : Finset Label},
    supp (cl (up (L := L))) S = Z → Ok (Tch L) S →
    (∀ i, bound star r κ α U V i ≠ ⊤) →
    ∀ hx : ∀ x ∈ occ S, up (L := L) x ∈ Z,
    let f := fun φ => ∫ ζ, sample U V S ζ (shrinkField ho (scalingDimension ε) hx φ) ∂μ
    ContDiff ℝ n f ∧ ∀ φ, BMS.Order.fieldJet n r f (evalAt star φ) ≤
      ((n+1:ℝ≥0∞) * (2^(occ S).card * ∏ i ∈ S, bound star r κ α U V i)) *
        ENNReal.ofReal (target star κ φ) := by
  obtain ⟨κ₀,hκ₀,hreg⟩ := mesh_regulator hs hr hB hF hn hσ hu
  refine ⟨κ₀/3,by positivity,?_⟩
  intro κ hk κ' hk' L ho hl ε he k n star h r hh hp U V α μ H Z hz S hS hc hf hx f
  have hy : ∀ x ∈ occ S, x.lev = 0 := fun x h => Nat.succ.inj (hz.2 _ (hx x h))
  have hκ := hk.1
  have hL : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have reg' := hreg _ (power_interval he) L hL k 0 (occ S) hy
  have hi : Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ (occ S) ζ)) μ := by
    rw [show α = _ from strength_eq L ε κ']
    exact (reg' (3*κ) ⟨by positivity,by linarith [hk.2]⟩ κ'
      ⟨hk'.1,by linarith [hk'.2]⟩ 0).2.1
  have J := weak_sample ho hc hσ' hh hκ H hy hi
  refine pull_bound ho hl he.2 hκ hy hz hx J.contDiff (star := star) ?_
  intro φ
  have hg := reg' κ ⟨hκ,by linarith [hk.2]⟩ κ' hk' φ
  have hg' : let b := fun ζ => reg star κ α (restrictSmooth σ hσ (occ S) ζ) φ
             Integrable b μ ∧ (∫ ζ, b ζ ∂μ) ≤ 2^(occ S).card * target star (3*κ) φ := by
    rw [show α = _ from strength_eq L ε κ']
    cases star
    · exact ⟨hg.2.2.1,hg.2.2.2.2.2⟩
    · exact ⟨hg.2.1,hg.2.2.2.2.1.trans_eq (mul_one _).symm⟩
  have ha : (∏ i ∈ S, bound star r κ α U V i) ≠ ⊤ := ENNReal.prod_ne_top fun i _ => hf i
  refine (average_bound J hp (evalAt star φ) ha hg'.1 (fun _ => (reg_pos ..).le)
    (fun ζ => sample_jet ho hc star hp ζ φ (data_size hy star r κ α))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_le_ofReal hg'.2) zero_le) zero_le).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  ac_rfl

end
end ConformalQFT.Lattice.Mesh.Occupation
