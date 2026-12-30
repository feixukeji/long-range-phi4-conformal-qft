import ConformalPhi4.Volume.ShortJets
import ConformalPhi4.BMSOrbitLocal

/-! Directional forms of B3 and B4 on a fine block of the torus. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Classical

variable {a L : ℕ} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε}
  {X : Finset (Site a)} {φ f ζ : Sm} {h : ℝ}

lemma down_line (L : ℕ) (e : ℝ) (φ f : Sm) (t : ℝ) :
    down L e (φ+t • f) = down L e φ + t • down L e f := by
  unfold down; rw [map_add,map_smul]

lemma C2_down (ho : Odd L) (he : 0 ≤ scalingDimension ε) (x : Grid) (f : Sm) :
    C2 x (down L ε f) ≤ C2 (ConformalPhi4.Lattice.par L x) f := by
  have hp : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  refine C2_le _ (apply_nonneg _ _) fun b hb y hy => ?_
  have hz := shrink_cube ho (block 0 x) ⟨y,hy,rfl⟩
  rw [down,pa_scl,scl_apply,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (L:ℝ)^(-scalingDimension ε) * (L:ℝ)⁻¹ ^ (b 0 + b 1 + b 2))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀
    (Real.rpow_le_one_of_one_le_of_nonpos hp (neg_nonpos.mpr he)) (by positivity)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp)))).trans (le_C2 f hb hz)

variable [NeZero a] [NeZero L] [NeZero P.L]

lemma Direction.down (hf : Direction h X f) (ho : Odd L) (he : 0 ≤ scalingDimension ε) :
    Direction h (children L X) (Volume.down L ε f) := by
  refine ⟨by rw [Nat.cast_mul]; exact down_periodic ho.pos hf.1 ε,fun x hx => ?_⟩
  rw [mem_child_chart,parent_reduce] at hx
  exact (C2_down ho he x f).trans (hf.2 _ hx)

omit [NeZero P.L] in
lemma down_direction (A : D.Dynamics P ε) (hf : Direction A.S.rg.h X f)
    {x : Site (a*P.L)} (hx : parent a P.L x ∈ X) :
    directionNorm A.S.rg.σ A.S.rg.hσ {lower P.L rep x}
      (restrictSmooth A.S.rg.σ A.S.rg.hσ _ (down P.L ε f)) ≤ A.S.rg.h := by
  have : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have he : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  refine directionNorm_restrict_le _ (h_pos A).le ?_
  intro y hy
  rw [mem_singleton.mp hy]
  apply (hf.down P.odd he).2
  change residue (a*P.L) (lower P.L rep x) ∈ children P.L X
  rw [residue_lower reduce_rep]; exact mem_child_chart.mpr hx

def pCost (_A : D.Dynamics P ε) := P.CL * (D.center P.L ε)^(1/4:ℝ)
def alpha (_A : D.Dynamics P ε) := fluctuationStrength P.L ε P.κ'

omit [NeZero P.L] in
lemma pCost_pos (A : D.Dynamics P ε) : 0 < pCost A :=
  mul_pos P.Cp (Real.rpow_pos_of_pos A.S.pos _)

omit [NeZero P.L] in
lemma single_copy (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) {x : Site (a*P.L)}
    (hp : φ ∈ periodicSet a) (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) :
    (actual a A g m n φ).p x ζ = fineP A g m n φ (lower P.L rep x) ζ := by
  have hi : Lift {parent a P.L x} rep := by
    refine ⟨fun _ _ => reduce_rep _,?_⟩
    intro i hi j hj _
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact ConformalPhi4.Lattice.touch_refl _
  rw [Nat.cast_mul] at hz
  exact (copy_p (NeZero.pos a) P.odd hi (down_periodic P.odd.pos hp ε)
    A.S.rg.hσ (quartic A g m n) (massTerm A g m n) _ _ x (mem_singleton_self _)).1 ζ hz

omit [NeZero P.L] in
lemma p_jet (h : A.Critical g m) (n : ℕ) (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) {x : Site (a*P.L)} (hx : parent a P.L x ∈ X) :
    let H := fun t : ℝ => (actual a A g m n (φ+t • f)).p x ζ
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤
      pCost A * Mode.joint.reg 6 P.κ (alpha A) (down P.L ε φ) ζ (lower P.L rep x) := by
  intro H
  let l := lower P.L rep x
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {l}
  let q := R ζ
  let u := R (down P.L ε φ)
  let v := R (down P.L ε f)
  let K := localP (l := l) (hσ := A.S.rg.hσ) (A.input g m n).g (A.input g m n).m
    (A.J.D.cov.C 0) (ctAt P.L ε A.J.D.cov)
  have he : H = fun t => K q (u + t • v) := by
    funext t
    unfold H
    rw [single_copy A g m n (hf.line hp t) hz]
    unfold fineP ordinaryP K
    rw [quartic_eq,massTerm_eq,ctAt,wick_next,wick_eq,down_line,map_add,map_smul]
  rw [he]
  have ht := A.trace_bound (X := {l}) (i := 0) (by simp [l,lower,block])
  obtain ⟨B,hB⟩ := ht.localP_regular (A.input g m n).g (A.input g m n).m
    (A.J.D.cov.C 0) (ctAt P.L ε A.J.D.cov) q
  change B.toFun = K q at hB
  have hd : ContDiff ℝ 9 (K q) := hB ▸ B.smooth
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hn : jointNorm A.S.rg.h P.κ (alpha A) K ≤ ENNReal.ofReal (pCost A) := by
    unfold K ctAt
    rw [show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring]
    exact (A.local_est.pBound l _ _ (1/64) (by norm_num) (by norm_num) (h.adm n).couplings).1
  have hq : fieldJet A.S.rg.h (K q) u / ENNReal.ofReal (jointReg P.κ (alpha A) q u) ≤
      ENNReal.ofReal (pCost A) :=
    (le_iSup_of_le q (le_iSup_of_le u le_rfl) : _ ≤ jointNorm A.S.rg.h P.κ (alpha A) K).trans hn
  have hr : jointReg P.κ (alpha A) q u =
      Mode.joint.reg 6 P.κ (alpha A) (down P.L ε φ) ζ l := by
    unfold q u R
    rw [jointReg,← map_add,largeReg_restrictSmooth,largeReg_restrictSmooth,fluct_prod]
    simp only [prod_singleton]; rfl
  rw [hr] at hq
  have h₁ := diagonalJet_le_activityJet _ (h_pos A) hd u v (down_direction A hf hx) (n := 9) le_rfl
  have h₂ := h₁.trans ((ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (Mode.reg_pos ..)).ne'
    ENNReal.ofReal_ne_top).mp hq)
  rw [← ENNReal.ofReal_mul (pCost_pos A).le] at h₂
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pCost_pos A).le (Mode.reg_pos ..).le)).mp h₂

omit [NeZero P.L] in
lemma v_jet (h : A.Critical g m) (he : P.A * ε ≤ 1) (n : ℕ)
    (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    {x : Site (a*P.L)} (hx : parent a P.L x ∈ X) :
    let H := fun t : ℝ => (actual a A g m n (φ+t • f)).v x
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤ 2 := by
  intro H
  have : NeZero P.L := ⟨P.odd.pos.ne'⟩
  let l := lower P.L rep x
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {l}
  let u := R (down P.L ε φ)
  let v := R (down P.L ε f)
  let V := potential (X := {l}) (hσ := A.S.rg.hσ) Set.univ
    (A.input g m n).g (A.input g m n).m (ctAt P.L ε A.J.D.cov)
  have hV : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (blockRegion {l}) V := by
    unfold V ctAt
    rw [show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring,← potential_full]
    exact (A.local_est.stability {l} 0 (by simp [l,lower,block]) (blockRegion {l})
      (region_meas _) (Set.Subset.refl _) _ _ (h.couplings he n)).2.1
  have ht := A.trace_bound (X := {l}) (i := 0) (by simp [l,lower,block])
  have hd : ContDiff ℝ 9 (fun y => Complex.exp (-V y)) :=
    (ht.potential_smooth MeasurableSet.univ _ _ _).neg.cexp
  have hh : H = fun t => Complex.exp (-V (u+t • v)) := by
    funext t
    have hh := actual_blockV A g m n (hf.line hp t) l
    rw [Slice.blockV,show residue (a*P.L) l = x from residue_lower reduce_rep x,
      down_line,map_add,map_smul] at hh
    exact hh
  rw [hh]
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hj := (diagonalJet_le_activityJet _ (h_pos A) hd u v
    (down_direction A hf hx) (n := 9) le_rfl).trans (stableJet hV _)
  have hnon : 0 ≤ quarticOn (blockRegion {l}) u :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hq := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num : (0:ℝ) ≤ 4))) hnon)
  refine (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    (hj.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [card_singleton,pow_one]
  exact mul_le_of_le_one_right zero_le_two hq

end
end ConformalPhi4.Volume
