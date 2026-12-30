import ConformalQFT.MeshLinearFine
import ConformalQFT.MeshLinearTaylor
import ConformalQFT.MeshLinearAvg
import ConformalQFT.MeshLinearSum
import ConformalPhi4.BMS.LinearTerm

/-! One branch of the linear insertion. For at most eight blocks the
probe cancellation is used in the small-field Taylor estimate. Larger
sets gain the required power from the covering inequality. -/
namespace ConformalQFT.Lattice.Mesh.Linear
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Linear
open scoped ENNReal ContDiff SchwartzMap Real FourierTransform
open private BMS.Order.Linear.small_weight BMS.Order.Linear.large_weight
  from ConformalPhi4.BMS.LinearTerm
open private quartic_nonneg from ConformalQFT.MeshPointwise
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option Elab.async false

variable {n L σ : ℕ} {hσ : 2 ≤ σ} {A J ε cmin c d b κ η : ℝ}
    {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

lemma background {M : ℕ} (hM : Odd M) (ho : Odd L) (hs' : 4 ≤ σ) (hJ : 1 ≤ J)
    (H : Contour.Scales n L A J ε c d) (hb : |b| ≤ J)
    {u : Input σ hσ} (hgm : InCouplingRange A d (1/6) u.g u.m)
    (X Z : Finset Blk) :
    let W := Occupation.unused (hσ := hσ) (Z := Z) M L ε u.g u.m b X
    let h := activityRadius c d
    let t := referenceRadius L ε
    ContDiff ℝ n W ∧
    (∀ φ, BMS.Order.fieldJet n h W φ ≤
      ENNReal.ofReal (2^Z.card * Real.exp (-(d/4)*quartic (M*L) (region M X) φ))) ∧
    (∀ φ, BMS.Order.fieldJet n h W φ ≤ 2^Z.card) ∧
    ∀ φ, BMS.Order.fieldJet n t W φ ≤ 2^Z.card := by
  intro W h t
  obtain ⟨h₁,h₂,h₃⟩ := H.scaled ho.pos hgm
  have w := (H.width_data hJ ho.pos false).1
  have w' := (H.width_data hJ ho.pos true).1
  exact ⟨(contDiff_infty.mp (potential_smooth (hM.mul ho) hs' _ _ _ _) n).neg.cexp,
    decay (hM.mul ho) hs' w h₁ h₂ h₃ hb (region M X),
    bounded (hM.mul ho) hs' w h₁ h₂ h₃ hb (region M X),
    bounded (hM.mul ho) hs' w' h₁ h₂ h₃ hb (region M X)⟩

private lemma factor_mono {G G' : ℝ} (hn : ℕ) (hc : 0 < cmin) (hg : 0 < G) (hle : G ≤ G') :
    ENNReal.ofReal (factor hn (control cmin G)) ≤ 1 + ENNReal.ofReal (factor hn (control cmin G')) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
  unfold factor BMS.Order.Linear.control
  gcongr

include hr hB hF in
theorem weighted_term (hn' : 9 ≤ n) (hσ' : 4 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ, ∃ T > (0:ℝ),
    ∀ cmin > (0:ℝ), ∃ G > (0:ℝ),
    ∀ {L : ℕ} (ho : Odd L), (4096:ℝ)^9 ≤ L →
    ∀ {A J ε c d b η : ℝ}, 1 ≤ J → |b| ≤ J → cmin ≤ c → 1 ≤ activityRadius c d →
    ∀ H : Contour.Scales n L A J ε c d, ∀ k : ℕ, ∀ u : Input σ hσ,
    Contour.InBox n L k A κ ε c d η u → RemainderSymmetry L 0 u.R →
    ∀ Z, IsPoly L 1 Z → ∀ X ∈ fibre L Z,
    let P := noise hs hn (power_interval H.1) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let U := branch (L^k) ho ε b P u Z X
    let h := activityRadius c d
    let t := referenceRadius L ε
    let a := baseCost n J T cmin G * ENNReal.ofReal (delta L (scalingDimension ε))
    ContDiff ℝ n U ∧
    polymerWeight L 0 Z * BMS.Order.fieldNorm n h κ U ≤
      a * (polymerWeight L 0 X * BMS.Order.fieldNorm n h κ (u.R X)) ∧
    polymerWeight L 0 Z * BMS.Order.zeroFieldNorm n t U ≤
      a * (polymerWeight L 0 X * star n h t κ (u.R X)) := by
  obtain ⟨κ₀,hκ₀,havg⟩ := Linear.avg (hσ := hσ) hs hr hB hF hn n hσ' hu
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hk κ' hk'
  obtain ⟨T,hT,hmean⟩ := havg κ hk κ' hk'
  refine ⟨T,hT,?_⟩
  intro cmin hmin
  obtain ⟨G₁,hG₁,hfine⟩ := Linear.fine (hσ := hσ) hn' hσ' hk.1 hmin
  obtain ⟨G₂,hG₂,htaylor⟩ := Linear.taylor_bound (hσ := hσ) hn' hσ' hk.1 hmin
  let G := max G₁ G₂
  refine ⟨G,hG₁.trans_le (le_max_left ..),?_⟩
  intro L ho hl A J ε c d b η hJ hb hc hh H k u hbox hsym Z hz X hi P U h t a
  have hl' : 180 ≤ L := by
    exact_mod_cast (show (180:ℝ) ≤ L by exact le_trans (by norm_num) hl)
  have hM : Odd (L^k) := ho.pow
  let Δ := scalingDimension ε
  obtain ⟨hx,he⟩ := info hi
  have hup := into hi
  have hd : 7/10 ≤ Δ := by unfold Δ scalingDimension; linarith [H.1.2]
  have hd' : 0 ≤ Δ := by linarith
  let S : BMS.Field σ hσ Z →L[ℝ] BMS.Field σ hσ X :=
    ⟨_,continuous_shrinkField ho hup Δ⟩
  have ht (v) (hv : directionNorm σ hσ Z v ≤ 1) : directionNorm σ hσ X (S v) ≤ 1 :=
    (direction_shrinkField ho hup _ v).trans (mul_le_one₀
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ho.pos) (neg_nonpos.mpr hd'))
      (apply_nonneg _ _) hv)
  obtain ⟨hv,hv₀,hv₁,hv₂⟩ := background (u := u) hM ho hσ' hJ H hb hbox.1 X Z
  have ht' := (BMS.Order.reference_bounds ho.pos H.ep).1
  have hav := hmean ho.pos H.1 k H.hp hx (u.R X) (hbox.2.2.2.1 X hx) (hsym.even X hx)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((le_polymerNorm ho.pos le_rfl hx _).trans hbox.2.2.2.2.1))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((le_polymerNorm ho.pos le_rfl hx _).trans hbox.2.2.2.2.2))
  unfold U branch localTerm
  simp only [dif_pos hup]
  by_cases h8 : X.card ≤ 8
  · simp only [if_pos h8]
    have hZ : Z.card ≤ 8 := he ▸ Finset.card_image_le.trans h8
    have hct : |(L:ℝ)^(-(2*Δ))*b| ≤ J := by
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)]
      exact (mul_le_of_le_one_left (abs_nonneg b) (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast ho.pos) (neg_nonpos.mpr (by positivity)))).trans hb
    obtain ⟨⟨hf,hU,_,hj,hz'⟩,heven,hflat⟩ := hfine G (le_max_left ..) hM ho.pos H hc hh hJ hct
      u.g u.m hbox.1 hx h8 P (u.R X) hav.1 hav.2
    have hf' := hf.comp S.contDiff
    have hw := cover_weight ho hl (by norm_num : (0:ℝ) ≤ 10) hx he
    refine ⟨hf'.mul hv,BMS.Order.Linear.small_weight hw
      (factor_mono n hmin hG₂ (le_max_right G₁ G₂)) ?_,BMS.Order.Linear.small_weight hw le_self_add ?_⟩
    · refine iSup_le fun φ => (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr
        (show 0 < largeReg κ φ from Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mpr ?_
      have ha := htaylor hM ho hl' H.1 H.2.2.1 hc hz hZ hx h8 hup hf heven hflat hU hj φ
      refine (BMS.Order.Fluct.jet_mul H.hp.le hf' hv φ).trans
        ((mul_le_mul ha (hv₀ φ) zero_le zero_le).trans ?_)
      have hq := quartic_nonneg (L^k*L) (region (L^k) X) φ
      have hC : 0 < control cmin G₂ := by unfold BMS.Order.Linear.control; positivity
      rw [mul_right_comm,mul_right_comm (ENNReal.ofReal (factor ..) * _)]
      exact mul_le_mul_of_nonneg_right (Projection.absorption
        (factor_pos n hC).le H.dp hq _ φ) zero_le
    · rw [one_mul,mul_comm ((2:ℝ≥0∞)^Z.card)]
      exact (BMS.Order.Fluct.jet_mul ht'.le hf' hv 0).trans (mul_le_mul
        ((origin hn' ho hl' hx h8 hup hd hf heven hflat t).trans
          (mul_le_mul_of_nonneg_left hz' zero_le)) (hv₂ _) zero_le zero_le)
  · simp only [if_neg h8]
    obtain ⟨hf,_,_,hj,hz'⟩ := hav.1
    have hf' := hf.comp S.contDiff
    have h9 : 9 ≤ X.card := by omega
    refine ⟨hf'.mul hv,BMS.Order.Linear.large_weight ho hl hx he h9 H.1.1 ?_,
      BMS.Order.Linear.large_weight ho hl hx he h9 H.1.1 ?_⟩
    · refine iSup_le fun φ => (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr
        (show 0 < largeReg κ φ from Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mpr ?_
      have hs' := (Projection.scaled_reg hk.1.le ho (by omega) H.1.2 hz hx hup φ).trans
        (regulatorOn_le_large hk.1.le _ _)
      rw [mul_right_comm _ ((2:ℝ≥0∞)^Z.card)]
      exact (BMS.Order.Fluct.jet_mul H.hp.le hf' hv _).trans (mul_le_mul
        ((BMS.Order.Fluct.jet_pull S ht hf _ _).trans ((hj _).trans (mul_le_mul_of_nonneg_left
          (ENNReal.ofReal_le_ofReal hs') zero_le))) (hv₁ _) zero_le zero_le)
    · refine (BMS.Order.Fluct.jet_mul ht'.le hf' hv 0).trans (mul_le_mul
        ((BMS.Order.Fluct.jet_pull S ht hf _ _).trans ?_) (hv₂ _) zero_le zero_le)
      rw [map_zero]
      exact hz'

end
end ConformalQFT.Lattice.Mesh.Linear
