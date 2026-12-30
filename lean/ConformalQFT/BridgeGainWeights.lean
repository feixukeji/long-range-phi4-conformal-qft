import ConformalQFT.BridgeGainLine

/-! Fine tilde weights for an arbitrary shell. The vacuum term is
estimated using the outgoing Wick covariance at the origin. -/
namespace ConformalQFT.Lattice.Bridge.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN
open Volume (reg along Direction JetBd rep reduce_rep h_pos)
open DCutoff (periodicSet)
open Mesh.Quotient.Gain (reg_one)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ}

lemma stable_line {Z : Finset Blk} {S : Set E3} {V : BMS.Field 6 A.S.rg.hσ Z → ℂ}
    (hv : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) S V)
    (hd : ContDiff ℝ 9 V) (u v : BMS.Field 6 A.S.rg.hσ Z)
    (hf : directionNorm 6 A.S.rg.hσ Z v ≤ A.S.rg.h) :
    let U := fun t : ℝ => Complex.exp (-V (u + t • v))
    ContDiff ℝ 9 U ∧ Jn 9 U 0 ≤ 2^Z.card * Real.exp (-(D.center P.L ε/4)*quarticOn S u) := by
  refine ⟨hd.neg.cexp.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((diagonalJet_le_activityJet _ (h_pos A) hd.neg.cexp u v hf (n := 9) le_rfl).trans
      (stableJet hv u))

lemma decay_le {Z : Finset Blk} (S : Set E3) (u : BMS.Field 6 A.S.rg.hσ Z) :
    Real.exp (-(D.center P.L ε/4)*quarticOn S u) ≤ 1 := by
  have hnon : 0 ≤ quarticOn S u :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num))) hnon)

def tilde (Y : Finset (Volume.Site a)) (φ : Sm) :=
  ∏ i ∈ Y, onSite A y (ctAt P.L ε J.D.cov) φ i

variable [NeZero a] (hy : A.S.rg.size y ≤ 1)

include hy in
lemma fine_jet (he : P.A * ε ≤ 1) {Y : Finset (Volume.Site a)} {φ f : Sm}
    (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h Y f) (i : Volume.Site a) (hi : i ∈ Y) :
    let U := fun t : ℝ => onSite A y (ctAt P.L ε J.D.cov) (φ+t • f) i
    ContDiff ℝ 9 U ∧ Jn 9 U 0 ≤ 2 := by
  intro U
  let l := Volume.block 0 (rep i)
  let R := restrictSmooth 6 (by decide) {l}
  let V := BMS.potential (X := {l}) (hσ := A.S.rg.hσ) Set.univ
    (A.S.rg.input y).g (A.S.rg.input y).m (ctAt P.L ε J.D.cov)
  have hl : ∀ z ∈ ({l} : Finset Blk), z.lev = 0 := by simp [l,Volume.block]
  have hV : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (blockRegion {l}) V := by
    unfold V ctAt
    rw [show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring,← potential_full]
    exact ((shell_est A J).stability {l} 0 hl (blockRegion {l})
      (region_meas _) (Set.Subset.refl _) _ _ (End.couplings A y hy he)).2.1
  have hd : ContDiff ℝ 9 V := (A.trace_bound hl).potential_smooth MeasurableSet.univ _ _ _
  have hv : directionNorm 6 (by decide) {l} (R f) ≤ A.S.rg.h := by
    refine directionNorm_restrict_le _ (h_pos A).le fun z hz => ?_
    rw [mem_singleton.mp hz]
    exact hf.2 (rep i) (by rwa [reduce_rep])
  have hU : U = fun t => Complex.exp (-V (R φ + t • R f)) := by
    funext t
    have hh := Volume.bare_potential A.S.rg.hσ (NeZero.pos a) (hf.line hp t)
      (A.S.rg.gbar + y.1) y.2.1 (ctAt P.L ε J.D.cov) l
    rw [show Volume.reduce a l.pos = i from reduce_rep i,input_g A y,input_m A y,
      map_add,map_smul] at hh
    exact hh
  rw [hU]
  obtain ⟨hs,hj⟩ := stable_line A hV hd (R φ) (R f) hv
  rw [card_singleton,pow_one] at hj
  exact ⟨hs,hj.trans (mul_le_of_le_one_right zero_le_two (decay_le A _ _))⟩

include hy in
lemma tilde_jet (he : P.A * ε ≤ 1) (Y : Finset (Volume.Site a)) :
    JetBd A.S.rg.h (4*P.κ) Y (tilde A J y Y) (2^Y.card) := by
  intro φ hp f hf
  let U := fun (i : Volume.Site a) (t : ℝ) => onSite A y (ctAt P.L ε J.D.cov) (φ+t • f) i
  have hd (i) (hi : i ∈ Y) : ContDiff ℝ 9 (U i) := (fine_jet A J y hy he hp hf i hi).1
  refine ⟨contDiff_prod hd,(Jn_prod_le Y hd 0).trans ?_⟩
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (reg_one (by linarith [P.κp] : 0 ≤ 4*P.κ) Y φ))
  rw [← Finset.prod_const]
  exact prod_le_prod (fun _ _ => Jn_nonneg ..) (fun i hi => (fine_jet A J y hy he hp hf i hi).2)

omit [NeZero a] in
include hy in
lemma vacuum_bound :
    |wc (A.S.rg.gbar + y.1) y.2.1 (ctAt P.L ε J.D.cov) 0| ≤ P.coeff * ε := by
  have h₁ : |ctAt P.L ε J.D.cov| ≤ N.K₁ := by
    have hc := (J.D.shortDistance 0 (zeroIndex 2).property 0 (by simp [euclideanLength])).2
    rw [pa_zero] at hc
    rw [ctAt,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      P.L1.le (by unfold scalingDimension; linarith [A.S.small.range.2]))).trans hc
  have h₂ : |A.S.rg.gbar + y.1 - D.center P.L ε| ≤ D.center P.L ε/2 := by
    have hh : 2*A.S.rg.a ≤ D.center P.L ε/2 := A.S.scales.box.quartic
    change |D.center P.L ε + y.1 - _| ≤ _
    rw [add_sub_cancel_left]
    exact ((A.S.rg.coord y).1.trans (mul_le_of_le_one_left A.S.rg.ap.le hy)).trans
      (by linarith [A.S.rg.ap])
  obtain ⟨_,_,_,_,h₀,_⟩ := wick_coefficient_bounds A.S.small.range.1 N.lo_pos
    A.S.estimates.1 A.S.estimates.2.1 h₂ (End.mass A y hy) h₁
  simpa [wc] using h₀

include hy in
lemma tilde_zero (he : P.coeff * ε ≤ 1/2048) {Y : Finset (Volume.Site a)} (hY : Y.card = 1) :
    ‖1 - tilde A J y Y 0‖ ≤ 1/1024 := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp hY
  let x := Volume.block 0 (rep i)
  let z := wc (A.S.rg.gbar + y.1) y.2.1 (ctAt P.L ε J.D.cov) 0
  have hz : ‖-(z:ℂ)‖ ≤ 1/2048 := by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact (vacuum_bound A J y hy).trans he
  have hh := Volume.bare_potential A.S.rg.hσ (NeZero.pos a) (Volume.periodic_zero a)
    (A.S.rg.gbar + y.1) y.2.1 (ctAt P.L ε J.D.cov) x
  rw [Volume.potential_wc,show Volume.reduce a x.pos = i from reduce_rep i] at hh
  have hv : (∫ u in cb x, wc (A.S.rg.gbar + y.1) y.2.1 (ctAt P.L ε J.D.cov)
      (((0:Sm):E3 → ℝ) u)) = z := by
    change (∫ _ in cb x, z) = _
    simp [Measure.real]
  rw [hv] at hh
  rw [tilde,prod_singleton,onSite,hh,norm_sub_rev]
  exact (Complex.norm_exp_sub_one_le (hz.trans (by norm_num))).trans (by linarith)

end
end ConformalQFT.Lattice.Bridge.Gain
