import ConformalQFT.BridgeStepLocal

/-! The two one-site estimates along a periodic direction. The incoming
and rescaled outgoing Wick constants enter the noise difference separately. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN
open Volume (Slice parent lower rep down Direction Mode alpha pCost pCost_pos h_pos)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
attribute [local instance high] siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a]
  (h : A.S.rg.Adm (A.S.rg.input y)) {X : Finset (Volume.Site a)} {φ f ζ : Sm}

lemma p_copy {x : Volume.Site (a*P.L)} (hp : φ ∈ DCutoff.periodicSet a)
    (hz : ζ ∈ DCutoff.periodicSet (↑(a*P.L):ℝ)) :
    (portion A J y a φ).p x ζ =
      Volume.ordinaryP A.S.rg.hσ (A.S.rg.gbar + y.1) y.2.1 (J.D.cov.C 0)
        ((P.L:ℝ)^(-(2*dim ε))*J.D.cov.Cp 0) (down P.L ε φ) (lower P.L rep x) ζ := by
  have hi : Volume.Lift {parent a P.L x} rep := by
    refine ⟨fun _ _ => Volume.reduce_rep _,?_⟩
    intro i hi j hj _
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact ConformalPhi4.Lattice.touch_refl _
  rw [Nat.cast_mul] at hz
  exact (Volume.copy_p (NeZero.pos a) P.odd hi (Volume.down_periodic P.odd.pos hp ε)
    A.S.rg.hσ (A.S.rg.gbar + y.1) y.2.1 _ _ x (mem_singleton_self _)).1 ζ hz

include h
lemma p_jet (hp : φ ∈ DCutoff.periodicSet a) (hf : Direction A.S.rg.h X f)
    (hz : ζ ∈ DCutoff.periodicSet (↑(a*P.L):ℝ)) {x : Volume.Site (a*P.L)}
    (hx : parent a P.L x ∈ X) :
    let H := fun t : ℝ => (portion A J y a (φ+t • f)).p x ζ
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤
      pCost A * Mode.joint.reg 6 P.κ (alpha A) (down P.L ε φ) ζ (lower P.L rep x) := by
  intro H
  let l := lower P.L rep x
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {l}
  let q := R ζ
  let u := R (down P.L ε φ)
  let v := R (down P.L ε f)
  let K := localP (l := l) (hσ := A.S.rg.hσ) (A.S.rg.input y).g (A.S.rg.input y).m
    (J.D.cov.C 0) (ctAt P.L ε J.D.cov)
  have he : H = fun t => K q (u + t • v) := by
    funext t
    unfold H
    rw [p_copy A J y (hf.line hp t) hz]
    unfold Volume.ordinaryP
    rw [input_g A y,input_m A y,Volume.down_line,map_add,map_smul]
    rfl
  rw [he]
  have ht := A.trace_bound (X := {l}) (i := 0) (by simp [l,lower,Volume.block])
  obtain ⟨B,hB⟩ := ht.localP_regular (A.S.rg.input y).g (A.S.rg.input y).m
    (J.D.cov.C 0) (ctAt P.L ε J.D.cov) q
  change B.toFun = K q at hB
  have hd : ContDiff ℝ 9 (K q) := hB ▸ B.smooth
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hn : jointNorm A.S.rg.h P.κ (alpha A) K ≤ ENNReal.ofReal (pCost A) := by
    unfold K ctAt
    rw [show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring]
    exact ((shell_est A J).pBound l _ _ (1/64) (by norm_num) (by norm_num) h.couplings).1
  have hq : fieldJet A.S.rg.h (K q) u / ENNReal.ofReal (jointReg P.κ (alpha A) q u) ≤
      ENNReal.ofReal (pCost A) :=
    (le_iSup_of_le q (le_iSup_of_le u le_rfl) : _ ≤ jointNorm A.S.rg.h P.κ (alpha A) K).trans hn
  have hr : jointReg P.κ (alpha A) q u =
      Mode.joint.reg 6 P.κ (alpha A) (down P.L ε φ) ζ l := by
    unfold q u R
    rw [jointReg,← map_add,largeReg_restrictSmooth,largeReg_restrictSmooth,Volume.fluct_prod]
    simp only [prod_singleton]; rfl
  rw [hr] at hq
  have h₁ := diagonalJet_le_activityJet _ (h_pos A) hd u v (Volume.down_direction A hf hx)
    (n := 9) le_rfl
  have h₂ := h₁.trans ((ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (Mode.reg_pos ..)).ne'
    ENNReal.ofReal_ne_top).mp hq)
  rw [← ENNReal.ofReal_mul (pCost_pos A).le] at h₂
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pCost_pos A).le (Mode.reg_pos ..).le)).mp h₂

omit [NeZero a] in
lemma coupling_range (he : P.A * ε ≤ 1) :
    InCouplingRange P.A (D.center P.L ε) (1/6) (A.S.rg.input y).g (A.S.rg.input y).m :=
  ⟨h.couplings.1,h.couplings.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge A.S.pos (A.S.range.2.trans he) (by norm_num)) P.Ap.le)⟩

lemma v_jet (he : P.A * ε ≤ 1) (hp : φ ∈ DCutoff.periodicSet a)
    (hf : Direction A.S.rg.h X f) {x : Volume.Site (a*P.L)} (hx : parent a P.L x ∈ X) :
    let H := fun t : ℝ => (portion A J y a (φ+t • f)).v x
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤ 2 := by
  intro H
  have : NeZero P.L := ⟨P.odd.pos.ne'⟩
  let l := lower P.L rep x
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {l}
  let u := R (down P.L ε φ)
  let v := R (down P.L ε f)
  let V := BMS.potential (X := {l}) (hσ := A.S.rg.hσ) Set.univ
    (A.S.rg.input y).g (A.S.rg.input y).m (ctAt P.L ε J.D.cov)
  have hV : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (blockRegion {l}) V := by
    unfold V ctAt
    rw [show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring,← potential_full]
    exact ((shell_est A J).stability {l} 0 (by simp [l,lower,Volume.block]) (blockRegion {l})
      (region_meas _) (Set.Subset.refl _) _ _ (coupling_range A y h he)).2.1
  have ht := A.trace_bound (X := {l}) (i := 0) (by simp [l,lower,Volume.block])
  have hd : ContDiff ℝ 9 (fun ψ => Complex.exp (-V ψ)) :=
    (ht.potential_smooth MeasurableSet.univ _ _ _).neg.cexp
  have hh : H = fun t => Complex.exp (-V (u+t • v)) := by
    funext t
    have hh := block_weight A J y (hf.line hp t) l
    dsimp only [layer,Mesh.Quotient.Ordinary.continuousLayer] at hh
    rw [Slice.blockV,show Volume.residue (a*P.L) l = x from Volume.residue_lower Volume.reduce_rep x,
      Volume.down_line,map_add,map_smul] at hh
    exact hh
  rw [hh]
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hj := (diagonalJet_le_activityJet _ (h_pos A) hd u v
    (Volume.down_direction A hf hx) (n := 9) le_rfl).trans (stableJet hV _)
  have hnon : 0 ≤ quarticOn (blockRegion {l}) u :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hq := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num : (0:ℝ) ≤ 4))) hnon)
  refine (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    (hj.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [card_singleton,pow_one]
  exact mul_le_of_le_one_right zero_le_two hq

lemma v_product (he : P.A*ε ≤ 1) (hp : φ ∈ DCutoff.periodicSet a)
    (hf : Direction A.S.rg.h X f) (I : Finset (Volume.Site (a*P.L)))
    (hi : ∀ x ∈ I, parent a P.L x ∈ X) :
    let F := fun t : ℝ => Extraction.wt (portion A J y a (φ+t • f)).v I
    ContDiff ℝ 9 F ∧ Jn 9 F 0 ≤ 2^I.card := by
  have hh (x) (hx : x ∈ I) := v_jet A J y h he hp hf (hi x hx)
  let v := fun x (t : ℝ) => (portion A J y a (φ+t • f)).v x
  have hv : ∀ x ∈ I, ContDiff ℝ 9 (v x) := fun x hx => (hh x hx).1
  refine ⟨contDiff_prod hv,(Jn_prod_le I hv 0).trans ?_⟩
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Jn_nonneg ..) (fun x hx => (hh x hx).2)

end
end ConformalQFT.Lattice.Bridge
