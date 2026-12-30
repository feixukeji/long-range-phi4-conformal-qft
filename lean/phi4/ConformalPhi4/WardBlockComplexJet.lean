import ConformalPhi4.WardBlockComplexSlice

/-! Complex coupling estimates for individual sites and partial fibres. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) complexJetEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (k : ℕ)

section Linear
variable {σ L : ℕ} {hσ : 2 ≤ σ}

private lemma linear_potential {Y : Finset Blk} (S : Set E3) (hs : MeasurableSet S)
    (u v a b : ℂ) (c : ℝ) (φ : BMS.Field σ hσ Y) :
    potential S (a*u) (b*v) c φ =
      u * potential S a 0 c φ + v * potential S 0 b c φ := by
  simp only [potential,mul_sum,← sum_add_distrib,← integral_const_mul,zero_mul,add_zero,zero_add]
  refine sum_congr rfl fun i _ => ?_
  have ht := ((fieldHasTraces φ).1 i (zeroIndex 2)).1
  have hl : S ∩ cb i.val ⊆ cube i.val.pos := fun _ h => cb_sub_cube h.2
  rw [← integral_add]
  · refine setIntegral_congr_fun (hs.inter (cb_meas _)) fun y _ => ?_
    ring
  all_goals
    apply IntegrableOn.mono_set _ hl
    apply ContinuousOn.integrableOn_compact (cube_compact i.val.pos)
    first | unfold wick4 | unfold wick2
    fun_prop

theorem complex_partial (ho : Odd L) (hσ : 2 ≤ σ)
    {Z Y : Finset Blk} (hz : ∀ z ∈ Z, z.lev = 0+1) (hy : Y ⊆ kids L Z)
    (φ : Sm) (e : ℝ) (C : Cov) (g m : ℂ) :
    (∑ x ∈ Y, potential Set.univ g m (ctAt L e C)
      (restrictSmooth σ hσ {x} (down L e φ))) =
      potential (scaledRegion L Y) (((L:ℝ)^e : ℝ)*g)
        (((L:ℝ)^((3+e)/2) : ℝ)*m) (C.Cp 0) (restrictSmooth σ hσ Z φ) := by
  have h₁ := partial_potential ho hσ hz hy φ e C 1 0
  have h₂ := partial_potential ho hσ hz hy φ e C 0 1
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero] at h₁ h₂
  rw [linear_potential _ (scaled_meas ho.pos Y),← h₁,← h₂,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simpa only [one_mul] using linear_potential Set.univ MeasurableSet.univ g m 1 1
    (ctAt L e C) (restrictSmooth σ hσ {i} (down L e φ))
end Linear

variable {X : Finset (Site a)} {f ζ : Sm}

include hc hx hz in
lemma complex_p_jet (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    (hζ : ζ ∈ periodicSet (↑(a*P.L):ℝ)) {j : Site (a*P.L)} (hi : parent a P.L j ∈ X) :
    let H := fun t : ℝ => (discSlice a A g m k x z (φ+t • f)).p j ζ
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤
      pCost A * Mode.joint.reg 6 P.κ (alpha A) (down P.L ε φ) ζ (lower P.L rep j) := by
  intro H
  let l := lower P.L rep j
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ {l}
  let q := R ζ
  let u := R (down P.L ε φ)
  let v := R (down P.L ε f)
  let K := localP (l := l) (hσ := A.S.rg.hσ) (diskInput A g m k x z).g (diskInput A g m k x z).m
    (A.J.D.cov.C 0) (ctAt P.L ε A.J.D.cov)
  have he : H = fun t => K q (u + t • v) := by
    funext t
    unfold H
    rw [complex_p (hf.line hp t) A g m k x z j hζ]
    dsimp only [K,u,v,R,q,l]
    rw [down_line,map_add,map_smul]
  rw [he]
  have ht := A.trace_bound (X := {l}) (i := 0) (by simp [l,lower,block])
  obtain ⟨B,hB⟩ := ht.localP_regular (diskInput A g m k x z).g (diskInput A g m k x z).m
    (A.J.D.cov.C 0) (ctAt P.L ε A.J.D.cov) q
  change B.toFun = K q at hB
  have hd : ContDiff ℝ 9 (K q) := hB ▸ B.smooth
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hn : jointNorm A.S.rg.h P.κ (alpha A) K ≤ ENNReal.ofReal (pCost A) := by
    unfold K ctAt
    rw [show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring]
    exact (A.local_est.pBound l _ _ (1/64) (by norm_num) (by norm_num) (disk_adm hc hx hz k).couplings).1
  have hq : fieldJet A.S.rg.h (K q) u / ENNReal.ofReal (jointReg P.κ (alpha A) q u) ≤
      ENNReal.ofReal (pCost A) :=
    (le_iSup_of_le q (le_iSup_of_le u le_rfl) : _ ≤ jointNorm A.S.rg.h P.κ (alpha A) K).trans hn
  have hr : jointReg P.κ (alpha A) q u =
      Mode.joint.reg 6 P.κ (alpha A) (down P.L ε φ) ζ l := by
    unfold q u R
    rw [jointReg,← map_add,largeReg_restrictSmooth,largeReg_restrictSmooth,fluct_prod]
    simp only [prod_singleton]; rfl
  rw [hr] at hq
  have h₁ := diagonalJet_le_activityJet _ (h_pos A) hd u v (down_direction A hf hi) (n := 9) le_rfl
  have h₂ := h₁.trans ((ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (Mode.reg_pos ..)).ne'
    ENNReal.ofReal_ne_top).mp hq)
  rw [← ENNReal.ofReal_mul (pCost_pos A).le] at h₂
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pCost_pos A).le (Mode.reg_pos ..).le)).mp h₂


include hc hx hz room in
theorem complex_uncovered_jet
    {X : Finset (Site a)} {φ f : Sm} (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    (I : Finset (Site (a*P.L))) (hi : ∀ x ∈ I, parent a P.L x ∈ X) :
    let F := fun t : ℝ => Extraction.wt (discSlice a A g m k x z (φ+t • f)).v I
    ContDiff ℝ 9 F ∧ Jn 9 F 0 ≤ 2^X.card := by
  intro F
  let Z := X.image (upper rep)
  let Y := I.image (lower P.L rep)
  let S := scaledRegion P.L Y
  have hz0 := hz
  have hz : ∀ z ∈ Z, z.lev = 0+1 := upper_level _ _
  have hy : Y ⊆ kids P.L Z := by
    intro y hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    rw [mem_kids P.odd hz,up_lower]
    exact mem_image_of_mem _ (hi x hx)
  have hs : S ⊆ blockRegion Z := by
    rw [← scaled_kids P.odd hz]
    exact Set.iUnion₂_mono' fun y hY => ⟨y,hy hY,Set.Subset.refl _⟩
  let V := potential (X := Z) (hσ := A.S.rg.hσ) S
    (((P.L:ℝ)^ε : ℝ)*(diskInput A g m k x z).g) (((P.L:ℝ)^((3+ε)/2) : ℝ)*(diskInput A g m k x z).m) (A.J.D.cov.Cp 0)
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ Z
  have hV : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) S V :=
    (A.local_est.stability Z 1 hz S (scaled_meas P.odd.pos _) hs _ _ (disk_couplings hc room.small hx hz0 k)).2.2
  have hv : ContDiff ℝ 9 V :=
    (A.trace_bound hz).potential_smooth (scaled_meas P.odd.pos _) _ _ _
  have hd : directionNorm _ _ _ (R f) ≤ A.S.rg.h := by
    refine directionNorm_restrict_le f (h_pos A).le ?_
    intro x hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    exact hf.2 (rep i) (by rwa [reduce_rep])
  have hF : F = fun t => Complex.exp (-V (R φ + t • R f)) := by
    funext t
    have hq := complex_partial P.odd A.S.rg.hσ hz hy (φ+t • f) ε A.J.D.cov
      (diskInput A g m k x z).g (diskInput A g m k x z).m
    rw [← map_smul,← map_add]
    change _ = Complex.exp (-potential _ _ _ _ _)
    rw [← hq,← sum_neg_distrib,Complex.exp_sum,prod_image (lower_inj reduce_rep).injOn]
    refine prod_congr rfl fun i _ => ?_
    have hw := complex_base (hf.line hp t) A g m k x z (lower P.L rep i)
    rw [residue_lower reduce_rep] at hw
    exact hw
  rw [hF]
  refine ⟨(hv.neg.cexp).comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hj := (diagonalJet_le_activityJet _ (h_pos A) hv.neg.cexp (R φ) _ hd
    (n := 9) le_rfl).trans (stableJet hV _)
  have hnon : 0 ≤ quarticOn S (R φ) :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hq := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num : (0:ℝ) ≤ 4))) hnon)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hj.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_of_le_one_right (by positivity) hq).trans (pow_le_pow_right₀ one_le_two card_image_le))))

end
end ConformalPhi4.Volume
