import ConformalPhi4.WardBlockUpdate

/-! The perturbed slice has the exact Wick weight of the next state,
including when the new state is not on the critical curve. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
variable {p : A.S.rg.Point} (hp : A.S.rg.Adm (A.S.rg.input p)) {φ : Sm}
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable [NeZero P.L]
local instance (priority := high) coarseVelocityEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

def stateSite (a : ℕ) (A : D.Dynamics P ε) (p : A.S.rg.Point) (φ : Sm) :=
  bare (a := a) (A.S.rg.gbar + p.1) p.2.1 (D.P (scalingDimension ε) 0 1 0) φ

include hp in
omit [NeZero P.L] in
lemma state_couplings :
    let u := A.S.rg.input p
    nextCouplings P.L (scalingDimension ε) A.J.D.cov u.g u.m
      (stepRCoef P.L ε A.J.D.cov A.J.M.P u) =
      ((A.S.rg.input (A.J.flow.f p)).g,(A.S.rg.input (A.J.flow.f p)).m) := by
  dsimp only
  rw [A.J.flow_eq hp]
  unfold stepRCoef
  rw [show -(3-ε)/2 = -(2*scalingDimension ε) by unfold scalingDimension; ring]
  rfl

include hφ in
lemma state_grouped (A : D.Dynamics P ε) (p : A.S.rg.Point) (i : Site a) :
    (stateSlice a A p φ).grouped i =
      Complex.exp (-coarsePotential P.L ε A.J.D.cov (A.S.rg.input p).g (A.S.rg.input p).m
        (restrictSmooth A.S.rg.σ A.S.rg.hσ {upper rep i} φ)) := by
  have hi : Lift {i} rep := by
    refine ⟨fun _ _ => reduce_rep _,?_⟩
    intro x hx y hy _
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    exact ConformalPhi4.Lattice.touch_refl _
  have hc : ((univ : Finset (Site (a*P.L))).filter (fun x => parent a P.L x = i)).image
      (lower P.L rep) = kids P.L {upper rep i} := by
    have he := children_kids P.odd hi
    simp only [children,mem_singleton,image_singleton] at he
    exact he
  have hf := fibre_potential P.odd (l := upper rep i) rfl A.S.rg.hσ φ ε A.J.D.cov
    (A.S.rg.gbar+p.1) p.2.1
  rw [state_g A p] at hf
  erw [← hf,← sum_neg_distrib,Complex.exp_sum,← hc,prod_image (lower_inj reduce_rep).injOn]
  refine prod_congr rfl fun x _ => ?_
  erw [← state_block hφ A p,Slice.blockV,residue_lower reduce_rep]

include ha hp hφ in
theorem state_coarse : (stateSlice a A p φ).coarse = stateSite a A (A.J.flow.f p) φ := by
  funext i
  let s := stateSlice a A p φ
  let l := upper rep i
  have hl : l.lev = 1 := rfl
  have hi : residue a l = i := reduce_rep i
  have hv : s.vac i = ∏ W ∈ sm P.L l, Complex.exp (s.F₀ (project a W) i) := by
    rw [small_prod ha P.odd.pos l (fun W => Complex.exp (s.F₀ W i)),hi]; unfold Slice.vac; congr!
  have hf : newW s.grouped s.factor (small a) i =
      s.grouped i * ∏ W ∈ sm P.L l, s.factor (project a W) i := by
    rw [small_prod ha P.odd.pos l (fun W => s.factor W i),hi]; unfold newW; congr!
  have hf' : ∏ W ∈ sm P.L l, s.factor (project a W) i =
      (∏ W ∈ sm P.L l, Complex.exp (s.F₀ (project a W) i)) *
        Complex.exp (∑ W ∈ sm P.L l, counterField A p φ W l) := by
    rw [Complex.exp_sum,← prod_mul_distrib]
    refine prod_congr rfl fun W hw => ?_
    have hw' := state_field (A := A) hp ha hφ hl hw
    rw [hi] at hw'
    rw [← Complex.exp_add,← hw']; rfl
  have hu := potential_nextCouplings A.local_est P.odd (A.S.rg.input p) hp hl
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ)
  dsimp only at hu
  erw [state_couplings (A := A) hp] at hu
  change s.coarse i = _
  rw [Slice.coarse,hf,hf',← hv,mul_left_comm (s.grouped i),inv_mul_cancel_left₀ (s.vac_ne i)]
  have hs := state_grouped hφ A p i
  change s.grouped i = _ at hs
  have hw := bare_potential A.S.rg.hσ (NeZero.pos a) hφ (A.S.rg.gbar + (A.J.flow.f p).1)
    (A.J.flow.f p).2.1 (D.P (scalingDimension ε) 0 1 0) l
  rw [show reduce a l.pos = i from hi,state_g A (A.J.flow.f p),← wick_next A] at hw
  rw [hs,← Complex.exp_add,stateSite,← wick_next A,hw]
  erw [hu,neg_sub,sub_eq_add_neg,add_comm]
  rfl

include hp in
omit [NeZero P.L] in
lemma state_pos : 0 < A.S.rg.gbar + p.1 := by
  have h := hp.couplings.1
  rw [← state_g A p,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  change |A.S.rg.gbar + p.1 - A.S.rg.gbar| ≤ A.S.rg.gbar / 2 at h
  linarith [A.S.rg.gp,(abs_le.mp h).1]

end
end ConformalPhi4.Volume
