import ConformalQFT.MeshMatched
import ConformalQFT.MeshPolyJet
import ConformalPhi4.BMS.LinearFine

/-! Local bounds for the ordinary-power projection. The differentiated
exponential pays for the polynomial at the large-field radius. At the
reference radius the polynomial is evaluated at zero. -/
namespace ConformalQFT.Lattice.Mesh.Linear
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Linear BMS.Order.Interpolation
open scoped ENNReal ContDiff
open private finite_stable sample_maps sample_mass sample_action sample_quartic
  from ConformalQFT.MeshStability
open private quartic_nonneg from ConformalQFT.MeshPointwise
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

variable {σ n M L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    {J A d κ c cmin ε b r s t : ℝ} {g m : ℂ} {P : Measure Sm}
local notation "V" => BMS.Field σ hσ X
local notation "q" => directionNorm σ hσ X
local notation "h₀" => activityRadius c d
local notation "t₀" => referenceRadius L ε

lemma decay (hM : Odd M) (hs : 4 ≤ σ) (W : Width n J d s r t)
    (hr : d/2 ≤ g.re) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ J)
    (Y : Finset Site) (φ : V) :
    BMS.Order.fieldJet n r (fun ψ => Complex.exp (-meshPotential M Y g m b ψ)) φ ≤
      ENNReal.ofReal (2^X.card * Real.exp (-(d/4) * quartic M Y φ)) := by
  obtain ⟨T,hT,he⟩ := sample_maps hM hs (X := X) (hσ := hσ) Y
  have hmass := (sample_mass hM Y X).trans
    (Nat.cast_le.mpr (show active M Y X ≤ X.card from Finset.card_filter_le _ _))
  exact finite_stable n q T hT (by positivity) hmass W.big W.dp W.small hr hg hm hb W.hp W.hs φ
    (sample_action he g m b) (sample_quartic he φ)

lemma bounded (hM : Odd M) (hs : 4 ≤ σ) (W : Width n J d s r t)
    (hr : d/2 ≤ g.re) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ J)
    (Y : Finset Site) (φ : V) :
    BMS.Order.fieldJet n r (fun ψ => Complex.exp (-meshPotential M Y g m b ψ)) φ ≤ 2^X.card := by
  have hu : Real.exp (-(d/4) * quartic M Y φ) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [W.dp]) (quartic_nonneg _ _ _))
  refine (decay hM hs W hr hg hm hb Y φ).trans
    ((ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hu)).trans_eq ?_)
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

lemma poly_cost (hn : 9 ≤ n) (hs : 4 ≤ σ) (hM : Odd M) (hl : 1 ≤ L)
    (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (hJ : 0 < J) (hb : |b| ≤ J)
    (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hr : 1 ≤ r) (hr' : d*r^4 ≤ 1)
    {R : V → ℂ} (hs' : ContDiff ℝ n (mean P R))
    {U : ℝ≥0∞} (hu : U ≠ ⊤) (hf : BMS.Order.zeroFieldNorm n r (mean P R) ≤ U)
    (φ : V) :
    let a := extractR P (restrictSmooth σ hσ X) R g m b
    ContDiff ℝ n (meshPoly (hσ := hσ) (X := X) M a) ∧
    BMS.Order.fieldJet n r (meshPoly M a) φ ≤ polyFee n J * U * ENNReal.ofReal ((q φ/r+1)^4) := by
  have ha := BMS.Order.Readout.bound hn hl hx h8 hJ hb hg hm hr hr' ENNReal.toReal_nonneg
    hs' (hf.trans_eq (ENNReal.ofReal_toReal hu).symm)
  intro a
  obtain ⟨hv,hj⟩ := Mesh.poly_jet n hM (trace_bound_uniform hs) h8 hr
    (show Coeff r (BMS.Order.Readout.cost J * U.toReal) a from ha) φ
  refine ⟨hv,hj.trans_eq ?_⟩
  have hp := BMS.Order.Linear.price_pos n
  have hc := BMS.Order.Readout.cost_pos hJ
  rw [polyFee,← mul_assoc,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ BMS.Order.Linear.price n * BMS.Order.Readout.cost J),
    ENNReal.ofReal_toReal hu]

lemma weighted (hM : Odd M) (hs : 4 ≤ σ)
    (h8 : X.card ≤ 8) (hk : 0 < κ) (hmin : 0 < cmin) (hc : cmin ≤ c)
    (hd : d ∈ Ioc (0:ℝ) 1) (W : Width n J d s h₀ t)
    (hr : d/2 ≤ g.re) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ J)
    {G : ℝ} (hG : 0 < G) (φ : V)
    (hp : q φ ^ 4 ≤ G * d ^ (-(↑(4:ℕ):ℝ)/4) * Real.exp (1/8*d*quartic M ∅ φ) * largeReg κ φ) :
    ENNReal.ofReal ((q φ/h₀ + 1)^4) *
      BMS.Order.fieldJet n h₀ (fun ψ => Complex.exp (-meshPotential M ∅ g m b ψ)) φ ≤
      (1 + ENNReal.ofReal (Projection.growth cmin G 4)) * 2^8 *
        ENNReal.ofReal (largeReg (2*κ) φ) := by
  have hgrad := GaussianSquare.grad_nonneg φ
  have hq := quartic_nonneg M ∅ φ
  have hd' := hd.1
  have h₁ : 1 ≤ Real.exp (1/8*d*quartic M ∅ φ) * largeReg κ φ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (Real.one_le_exp (by positivity))
  rw [mul_assoc _ (Real.exp _) (largeReg _ _)] at hp
  have hu := Projection.growth_bound hd' (hmin.trans_le hc) h₁ (apply_nonneg q _) hp
  have hmon : Projection.growth c G 4 ≤ Projection.growth cmin G 4 := by
    unfold Projection.growth
    gcongr
  have ht := hu.trans (mul_le_mul_of_nonneg_right hmon (zero_le_one.trans h₁))
  have hv := decay hM hs W hr hg hm hb ∅ φ
  refine (mul_le_mul (ENNReal.ofReal_le_ofReal ht) hv zero_le zero_le).trans ?_
  rw [← mul_assoc (Projection.growth ..)]
  refine (Projection.absorption (Projection.growth_pos hmin G 4).le hd' hq _ φ).trans ?_
  refine mul_le_mul (mul_le_mul le_add_self (pow_le_pow_right₀ (by norm_num) h8)
    zero_le zero_le) (ENNReal.ofReal_le_ofReal ?_) zero_le zero_le
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hgrad)

theorem fine (hn : 9 ≤ n) (hs : 4 ≤ σ) (hk : 0 < κ) (hmin : 0 < cmin) :
    ∃ G₀ > (0:ℝ), ∀ G ≥ G₀, ∀ {M L : ℕ}, Odd M → 1 ≤ L →
    ∀ {ε d c A J b : ℝ}, Contour.Scales n L A J ε c d → cmin ≤ c → 1 ≤ activityRadius c d →
    1 ≤ J → |b| ≤ J → ∀ (g m : ℂ), InCouplingRange A d (1/6) g m →
    ∀ {X : Finset Blk}, IsPoly L 0 X → X.card ≤ 8 → ∀ (P : Measure Sm) (R : BMS.Field σ hσ X → ℂ)
    {U W : ℝ≥0∞}, AvgBounds n (activityRadius c d) (referenceRadius L ε) κ (mean P R) U W →
    (∀ φ, mean P R (-φ) = mean P R φ) →
    let f := adjustedR M P g m b R
    let p := subFee n J cmin G
    AvgBounds n (activityRadius c d) (referenceRadius L ε) κ f (p * U) (p * W) ∧
      (∀ φ, f (-φ) = f φ) ∧ Projection.flat (bar X) f := by
  obtain ⟨G₀,hG₀,hw⟩ := Mesh.pointwise_field_bound 4 σ hs κ (1/8) hk (by norm_num)
  refine ⟨G₀,hG₀,?_⟩
  intro G hG M L hM hl ε d c A J b H hc hh hJ hb g m hgm X hx h8 P R U W hav hev
  obtain ⟨hf,hU,hW,hj,hz⟩ := hav
  obtain ⟨hr,hg,hm,_⟩ := BMS.Order.local_couplings hl H.ep H.2.1 H.dp H.msmall hgm
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hl
  have ht : 1 ≤ referenceRadius L ε := Real.one_le_rpow h₁ (by linarith [H.1.1])
  have hcap := BMS.Order.Stability.cap_bounds n J
  have h₄ : d * (activityRadius c d)^4 ≤ 1 := (BMS.Order.radius_fourth H.dp c).trans_le
    (pow_le_one₀ H.cp.le (H.2.2.2.2.1.trans hcap.2))
  let F := mean P R
  let a := extractR P (restrictSmooth σ hσ X) R g m b
  let v := meshPotential (hσ := hσ) (X := X) M ∅ g m b
  have hzero : BMS.Order.zeroFieldNorm n (activityRadius c d) F ≤ U := (hj 0).trans_eq
    (by rw [Projection.zero_reg,ENNReal.ofReal_one,mul_one])
  have hp := Linear.poly_cost hn hs hM hl hx h8 (zero_lt_one.trans_le hJ) hb hg hm hh h₄ hf hU hzero
  have hv : ContDiff ℝ n (fun ψ => Complex.exp (-v ψ)) :=
    (contDiff_infty.mp (potential_smooth hM hs ∅ g m b) n).neg.cexp
  have ha : ContDiff ℝ n (meshPoly (hσ := hσ) (X := X) M a) := (hp 0).1
  have h9 : (9:WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hf' : ContDiff ℝ 9 F := hf.of_le h9
  have hv' := (ha.mul hv).of_le h9
  refine ⟨⟨hf.sub (ha.mul hv),ENNReal.mul_ne_top subFee_fin hU,
    ENNReal.mul_ne_top subFee_fin hW,?_,?_⟩,?_,?_⟩
  · intro φ
    refine (jet_sub hf (ha.mul hv) _ φ).trans ((add_le_add (hj φ)
      ((BMS.Order.Fluct.jet_mul H.hp.le ha hv φ).trans
        (mul_le_mul_of_nonneg_right (hp φ).2 zero_le))).trans ?_)
    rw [subFee,add_mul,one_mul,add_mul]
    refine add_le_add le_rfl ?_
    rw [mul_assoc (polyFee .. * _)]
    have hmass : 1/2 ≤ remaining M ∅ X := by
      have hM' : (0:ℝ) < M := by exact_mod_cast hM.pos
      rw [remaining_eq hM hx.2,Finset.sdiff_empty,region_card hM hx.2,Nat.cast_mul,Nat.cast_pow,
        mul_div_cancel_right₀ _ (by positivity)]
      exact le_trans (by norm_num : (1/2:ℝ) ≤ 1) (by exact_mod_cast Finset.card_pos.mpr hx.1.1)
    have hfield := (hw hl hx h8 hM ∅ hmass d H.2.2.1 φ 4 le_rfl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg H.dp.le _))
        (Real.exp_pos _).le) (show 0 ≤ largeReg κ φ from (Real.exp_pos _).le))
    have hwt := weighted hM hs h8 hk hmin hc H.2.2.1
      (H.width_data hJ hl false).1 hr hg hm hb (hG₀.trans_le hG) φ hfield
    refine (mul_le_mul_of_nonneg_left hwt zero_le).trans_eq ?_
    ring
  · have ht' := (Linear.poly_cost hn hs hM hl hx h8 (zero_lt_one.trans_le hJ) hb hg hm ht
      (H.ref hl) hf hW hz 0).2
    rw [map_zero,zero_div,zero_add,one_pow,ENNReal.ofReal_one,mul_one] at ht'
    have hv₀ : BMS.Order.fieldJet n (referenceRadius L ε) (fun ψ => Complex.exp (-v ψ)) 0 ≤ 2^8 :=
      (bounded (X := X) (hσ := hσ) hM hs (H.width_data hJ hl true).1 hr hg hm hb ∅ 0).trans
        (pow_le_pow_right₀ (by norm_num) h8)
    refine (jet_sub hf (ha.mul hv) _ 0).trans ((add_le_add hz
      ((BMS.Order.Fluct.jet_mul (zero_le_one.trans ht) ha hv 0).trans
        (mul_le_mul ht' hv₀ zero_le zero_le))).trans ?_)
    rw [subFee,add_mul,one_mul]
    refine add_le_add le_rfl ?_
    rw [mul_right_comm (polyFee ..) _ ((2:ℝ≥0∞)^8)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right zero_le le_self_add) zero_le) zero_le
  · intro ψ
    simp only [adjustedR,show averagedR P (restrictSmooth σ hσ X) R (-ψ) =
      averagedR P (restrictSmooth σ hσ X) R ψ from hev ψ,Mesh.wick_poly,Mesh.poly_even hM]
  · have hq : a = extract X g m b F := extract_eq _ _ _ hf'
    change Projection.flat (bar X) (fun φ => F φ - meshPoly M a φ * Complex.exp (-v φ))
    rw [hq]
    rw [hq] at hv'
    exact Mesh.matched hM hx.1.1 g m b hf' hv'

end
end ConformalQFT.Lattice.Mesh.Linear
