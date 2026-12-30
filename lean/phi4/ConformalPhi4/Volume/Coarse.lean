import ConformalPhi4.Volume.Actual
import ConformalPhi4.BMSOrbitPotential

/-! The entire fibre gives the next Wick weight after vacuum division. -/
open Finset MeasureTheory
open scoped Pointwise
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Extraction Classical

variable {a L σ : ℕ} {l : Blk} {φ : Sm}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε}

lemma potential_wc (hσ : 2 ≤ σ) (φ : Sm) (g m c : ℝ) (x : Blk) :
    potential Set.univ g m c (restrictSmooth σ hσ {x} φ) =
      ((∫ y in cb x, wc g m c ((φ : E3 → ℝ) y) : ℝ) : ℂ) := by
  rw [potential_block]
  refine congrArg Complex.ofReal (setIntegral_congr_fun (cb_meas x) fun y _ => ?_)
  unfold wc wick4 wick2
  ring

theorem fibre_potential (ho : Odd L) (hl : l.lev = 1) (hσ : 2 ≤ σ) (φ : Sm)
    (e : ℝ) (C : Cov) (g m : ℝ) :
    (∑ x ∈ kids L {l}, potential Set.univ g m (ctAt L e C)
      (restrictSmooth σ hσ {x} (down L e φ))) =
    coarsePotential L e C g m (restrictSmooth σ hσ {l} φ) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  let f := fun y : E3 => wc ((L:ℝ)^e*g) ((L:ℝ)^((3+e)/2)*m) (C.Cp 0) ((φ:E3 → ℝ) y)
  have hf : Continuous f := by unfold f wc; have := sm_cont φ; fun_prop
  have he (y : E3) : wc g m (ctAt L e C) ((down L e φ:E3 → ℝ) y) =
      ((L:ℝ)^3)⁻¹ * f ((L:ℝ)⁻¹ • y) := by
    rw [down,scl_apply,ctAt,wc_scale ho.pos]
    rw [show 3-4*scalingDimension e = e by unfold scalingDimension; ring,
        show 3-2*scalingDimension e = (3+e)/2 by unfold scalingDimension; ring]
  have hscale (x : Blk) :
      (∫ y in cb x, wc g m (ctAt L e C) ((down L e φ:E3 → ℝ) y)) =
        ∫ y in (L:ℝ)⁻¹ • cb x, f y := by
    simp_rw [he]
    rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos (volume : Measure E3)
      f _ (inv_pos.mpr hp)]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul, inv_pow, inv_inv]
    rw [inv_mul_cancel_left₀ (by positivity)]
  rw [coarsePotential,← Complex.ofReal_mul,← Complex.ofReal_mul]
  simp only [potential_wc,hscale,← Complex.ofReal_sum]
  refine congrArg Complex.ofReal ?_
  have hh (x) (hx : x ∈ kids L {l}) : x.lev = 0 := by
    have h := congrArg Blk.lev ((Bulk.kids_one ho hl).mp hx)
    simp only [up,hl] at h; omega
  let u := (Homeomorph.smulOfNeZero ((L:ℝ)⁻¹) (inv_ne_zero hp.ne') : E3 ≃ₜ E3).toMeasurableEquiv
  have hu : (⋃ x ∈ kids L {l}, (L:ℝ)⁻¹ • cb x) = cb l := by
    rw [← Set.smul_set_iUnion₂,← FSp.smul_cb ho (j := 0) hl,inv_smul_smul₀ hp.ne']
  change _ = ∫ y in cb l, f y
  rw [← hu]
  symm
  apply integral_biUnion_finset
  · exact fun x _ => u.measurableSet_image.mpr (cb_meas x)
  · exact fun x hx y hy hne => (FSp.cb_disj hh hx hy hne).image
      (u.injective.injOn (s := Set.univ)) (Set.subset_univ _) (Set.subset_univ _)
  · intro x hx
    refine (ct_cb hf l).mono_set ?_
    rw [← (Bulk.kids_one ho hl).mp hx]
    exact shrink_cb ho x

def siteWeight (a : ℕ) (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) :=
  bare (a := a) (quartic A g m n) (massTerm A g m n) (D.P (scalingDimension ε) 0 1 0) φ

lemma wick_eq (A : D.Dynamics P ε) :
    A.J.D.cov.C 0 = D.P (scalingDimension ε) 0 1 0 := by
  change (A.J.D.C : E3 → ℝ) 0 = _
  rw [A.wick]; rfl

lemma wick_next (A : D.Dynamics P ε) :
    A.J.D.cov.Cp 0 = D.P (scalingDimension ε) 0 1 0 := by
  change (A.J.D.Cp : E3 → ℝ) 0 = _
  rw [A.next]; exact wick_eq A

theorem next_couplings (h : A.Critical g m) (n : ℕ) :
    let u := A.input g m n
    nextCouplings P.L (scalingDimension ε) A.J.D.cov u.g u.m
      (stepRCoef P.L ε A.J.D.cov A.J.M.P u) =
      ((A.input g m (n+1)).g,(A.input g m (n+1)).m) := by
  dsimp only
  unfold Dynamics.input
  rw [h.step]
  unfold stepRCoef
  rw [show -(3-ε)/2 = -(2*scalingDimension ε) by unfold scalingDimension; ring]
  rfl

variable [NeZero a] [NeZero P.L]

local instance (priority := high) coarseEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

omit [NeZero P.L] in
theorem actual_blockV (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (hp : φ ∈ periodicSet a) (x : Blk) :
    (actual a A g m n φ).blockV x =
      Complex.exp (-potential Set.univ (A.input g m n).g (A.input g m n).m (ctAt P.L ε A.J.D.cov)
        (restrictSmooth A.S.rg.σ A.S.rg.hσ {x} (down P.L ε φ))) := by
  have hψ : down P.L ε φ ∈ periodicSet (↑(a*P.L):ℝ) := by
    rw [Nat.cast_mul]; exact down_periodic P.odd.pos hp _
  rw [← quartic_eq,← massTerm_eq,ctAt,wick_next]
  exact bare_potential _ (Nat.mul_pos (NeZero.pos a) P.odd.pos) hψ _ _ _ x

theorem actual_grouped (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (hp : φ ∈ periodicSet a) (i : Site a) :
    (actual a A g m n φ).grouped i =
      Complex.exp (-coarsePotential P.L ε A.J.D.cov (A.input g m n).g (A.input g m n).m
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
    (quartic A g m n) (massTerm A g m n)
  rw [quartic_eq,massTerm_eq] at hf
  rw [← hf,← sum_neg_distrib,Complex.exp_sum,← hc,prod_image (lower_inj reduce_rep).injOn]
  refine prod_congr rfl fun x _ => ?_
  rw [← actual_blockV A g m n hp,Slice.blockV,residue_lower reduce_rep]

theorem actual_coarse (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ) (hp : φ ∈ periodicSet a) :
    (actual a A g m n φ).coarse = siteWeight a A g m (n+1) φ := by
  funext i
  let s := actual a A g m n φ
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
        Complex.exp (∑ W ∈ sm P.L l, localField A g m n φ W l) := by
    rw [Complex.exp_sum,← prod_mul_distrib]
    refine prod_congr rfl fun W hw => ?_
    have hw' := actual_field ha h n hp hl hw
    rw [hi] at hw'
    rw [← Complex.exp_add,← hw']; rfl
  have hu := potential_nextCouplings A.local_est P.odd (A.input g m n) (h.adm n) hl
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ)
  dsimp only at hu
  erw [next_couplings h n] at hu
  change s.coarse i = _
  rw [Slice.coarse,hf,hf',← hv,mul_left_comm (s.grouped i),inv_mul_cancel_left₀ (s.vac_ne i)]
  have hs := actual_grouped A g m n hp i
  change s.grouped i = _ at hs
  have hw := bare_potential A.S.rg.hσ (NeZero.pos a) hp (quartic A g m (n+1))
    (massTerm A g m (n+1)) (D.P (scalingDimension ε) 0 1 0) l
  rw [show reduce a l.pos = i from hi,quartic_eq,massTerm_eq,← wick_next A] at hw
  rw [hs,← Complex.exp_add,siteWeight,← wick_next A,hw]
  erw [hu,neg_sub,sub_eq_add_neg,add_comm]
  rfl

end
end ConformalPhi4.Volume
