import ConformalQFT.MeshDisk
import ConformalQFT.MeshEntire
import ConformalQFT.MeshRadii

/-! Uniform bounds on the mesh interpolation path. The order of choice
is the regulator, the prefactor in the field radius, the blocking
factor, and then the allowed comparison couplings. There is no lower
bound on epsilon in terms of the coupling. -/
namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation BMS.Order.StepReg BMS.Order.Stability
open scoped ENNReal ContDiff SchwartzMap Real FourierTransform
open private strength_eq from ConformalQFT.MeshAverage
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] BMS.Order.Readout.count BMS.Order.Stability.rcount Dg QEstimate.count

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {n σ : ℕ} {hσ : 2 ≤ σ} {A : ℝ}

include hr hB hF in
theorem contours (hn' : 9 ≤ n) (hσ' : 4 ≤ σ) (hu : σ ≤ 10) (hA : 0 < A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ,
    ∃ c₀ > (0:ℝ), ∀ cmin > (0:ℝ), ∃ L₀ ≥ 180, ∀ L : ℕ, ∀ ho : Odd L, L₀ ≤ L →
    ∃ r > (0:ℝ), ∃ d₀ > (0:ℝ), ∀ {ε d c η : ℝ}, c ∈ Icc cmin c₀ →
      ∀ he : ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 2 → d ∈ Ioc 0 d₀ →
    ∀ (k : ℕ) (u : Input σ hσ), InBox n L k A κ ε c d η u →
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let f := Step.path F (power ε) ho k μ u
    let α := fluctuationStrength L ε κ'
    let h := activityRadius c d
    (∀ Y : Finset Blk, (∀ x ∈ Y, x.lev = 0) →
      Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ Y ζ)) μ) ∧
    (∀ z : ℂ, ∃ U : ∀ X, BMS.Order.DoubleActivity n σ hσ X,
      ∃ P : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l},
      Represents (L^k) L (cov F ε L k) (ct F ε L k) u z U P ∧
        BMS.Order.Fluct.Admissible L h κ α U P) ∧
    (∀ Z, IsPoly L 1 Z → EntireJet n (fun z => f z Z)) ∧
    (∀ z Z, Reg n (f z Z)) ∧
    ∀ {star z}, Fits star d η z r →
      polymerNorm L 1 0 (fun X => BMS.Order.Extract.charge n (width star L ε c d) κ star X
        (f z X)) ≤ ENNReal.ofReal 1 := by
  obtain ⟨J,hJ,hAJ,hcov⟩ := cov_control hB hF hn A
  have hj := zero_lt_one.trans_le hJ
  obtain ⟨ρ,hρ,havg⟩ := Occupation.blocked_estimate hs hr hB hF hn hσ hσ' hu
  obtain ⟨τ,hτ,hread⟩ := probe_bound hs hr hB hF hn n σ hn' hσ' hu
  obtain ⟨ν,hν,hrg⟩ := mesh_regulator hs hr hB hF hn hσ hu
  refine ⟨min (min ρ τ) (ν/3),by positivity,?_⟩
  intro κ hk κ' hk'
  have hκ := hk.1
  obtain ⟨hκ',hν'⟩ := le_min_iff.mp hk.2
  obtain ⟨hρ',hτ'⟩ := le_min_iff.mp hκ'
  obtain ⟨K₀,hK₀,hprobe⟩ := hread κ ⟨hκ,hτ'⟩ κ' hk'
  let T := BMS.Order.Readout.allowance J K₀ A
  have hT : 0 < T := BMS.Order.Readout.allowance_pos hj hK₀ hA
  obtain ⟨C,hC,hS⟩ := sob_exists hσ'
  obtain ⟨N,hN⟩ := exists_nat_ge (BMS.Order.Fluct.buffer 4 ^ 9)
  refine ⟨cap n J,(cap_bounds n J).1,fun cmin hmin =>
    ⟨max 180 N,le_max_left _ _,?_⟩⟩
  intro L ho hlarge
  have hl := (max_le_iff.mp hlarge).1
  have hp : BMS.Order.Fluct.buffer 4 ^ 9 ≤ (L:ℝ) :=
    hN.trans (by exact_mod_cast (max_le_iff.mp hlarge).2)
  obtain ⟨D,hD,hin⟩ := domain_input (hσ := hσ) (n := n) (by omega) hσ' ho.pos hJ hAJ hA hκ hk'
  obtain ⟨R,hR,r,hrr,hR',hi,hout,hvac,hmargin⟩ := choose_radii n L ho.pos hj hT hC hD hκ
  obtain ⟨d₀,hd₀,hthreshold⟩ := choose_threshold hn' ho.pos (A := A) (J := J) hmin
  refine ⟨r,hrr,d₀,hd₀,?_⟩
  intro ε d c η hc he hLe hd k u hbox μ f α h
  obtain ⟨hd',hsmall,hmu,hratio,_⟩ := hthreshold d hd ε he c hc.1
  have H : Scales n L A J ε c d :=
    ⟨he,hLe,⟨hd.1,hd'⟩,hmin.trans_le hc.1,hc.2,hsmall,hmu,hratio⟩
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have hM : Odd (L^k) := ho.pow
  have hC₁ := hcov ho.pos he k
  have hC₂ := hcov ho.pos he (k+1)
  have hcouple := H.couples ho.pos hbox.1 (hC₁ 0).1 (hC₂ 0).1
  have hi' {star z r} (hz : Fits star d η z r) := hin H hC₁ (hC₂ 0).1 ho u hbox hz
  have hdom (Y : Finset Blk) (hy : ∀ x ∈ Y, x.lev = 0) :
      Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ Y ζ)) μ := by
    rw [show α = _ from strength_eq L ε κ']
    exact (hrg _ (power_interval he) L hl' k 0 Y hy (3*κ) ⟨by positivity,by linarith⟩ κ'
      ⟨hk'.1,by linarith [hk'.2]⟩ 0).2.1
  have had (z : ℂ) : ∃ U : ∀ X, BMS.Order.DoubleActivity n σ hσ X,
      ∃ P : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l},
        Represents (L^k) L (cov F ε L k) (ct F ε L k) u z U P ∧
        BMS.Order.Fluct.Admissible L h κ α U P := by
    obtain ⟨r',hz⟩ := fits_any false hd.1 η z
    exact Contour.build hM hσ' ho.pos hJ (kernel_mono hbox.2.1 hAJ) hC₁ hbox.2.2.1
      hbox.2.2.2.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hi' hz))
  let Δ := scalingDimension ε
  let b := cov F ε L (k+1) 0
  let a := probes u μ (ct F ε L k)
  let v := added F (power ε) L k
  let gL := scalePower L Δ 4*u.g
  let mL := scalePower L Δ 2*u.m
  have hreg := havg κ ⟨hκ,hρ'⟩ κ' hk' ho hl ε he hLe k n h H.hp
  refine ⟨hdom,had,?_,?_,?_⟩
  · intro Z hz
    have hΔ : 0 ≤ (3-2*power ε)/2 := by rw [dimension]; unfold scalingDimension; linarith [he.2]
    apply Contour.path_entire F (power ε) ho k μ u hσ' hΔ H.hp hκ hdom hz
    rw [dimension]
    exact had
  · intro z Z
    obtain ⟨U,P,hup,ha⟩ := had z
    obtain ⟨hreg',_,_⟩ := hreg U P ha hM u.g u.m b
    unfold f
    rw [display F ε ho k μ u z hbox.2.2.1 hup]
    exact Contour.extract_reg (hM.mul ho) hσ' gL mL b _ _ _ hreg'
      (mark_reg hM ho hσ' Δ b v gL a z)
  · intro star z hz
    obtain ⟨U,P,hup,ha⟩ := had z
    obtain ⟨hreg',hsp,hout'⟩ := hreg U P ha hM u.g u.m b
    have hcoef := hprobe ho.pos he k hj hcouple.scaled hA H.cp H.dp (H.ref ho.pos)
      H.ratio u hcouple.gnorm hcouple.mnorm hbox.2.2.2.1 hbox.2.2.2.2.1 hbox.2.2.2.2.2
    have hcoef' := (alpha_bounds ho.pos he.1 hd.1 hT (a := a) (η := η) hcoef).2.2
    have htotal := hi' hz
    rw [← total_eq hup] at htotal
    have hw := (H.width_data hJ ho.pos star).1
    have ht := hout' star hp hw hmu hbox.1 (hC₂ 0).1
      (htotal.trans (ENNReal.ofReal_le_ofReal hi))
    unfold f
    rw [display F ε ho k μ u z hbox.2.2.1 hup]
    refine after_extraction (F := F) (u := u) hσ' hC hS ho hJ hT hκ H
      (fun y => (hC₁ y).1) (fun y => (hC₂ y).1) hbox.1 hcoef' hR hR' hvac hmargin hz
      _ hreg' hsp ?_
    refine ht.trans ((mul_le_mul_of_nonneg_left htotal zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (BMS.Order.Fluct.fee_pos ho 4).le)]
    exact ENNReal.ofReal_le_ofReal hout

end
end ConformalQFT.Lattice.Mesh.Contour
