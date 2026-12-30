import ConformalPhi4.Volume.Corners

/-! Identification of the source-free marked line on smooth fields. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Reblock Extraction Classical

variable {L : ℕ} {Z Y : Finset Blk}

lemma fluct_local (ho : Odd L) (hz : ∀ z ∈ Z, z.lev = 0+1) (hy : Y ⊆ Z)
    (γ : Measure Sm) {v w : Blk → ℂ} {K H : Finset Blk → Sm → ℂ} {p r : Blk → Sm → ℂ}
    (hv : ∀ x, up (L := L) x ∈ Y → v x = w x)
    (hk : ∀ W, (∀ x ∈ W, up (L := L) x ∈ Y) → K W = H W)
    (hp : ∀ x, up (L := L) x ∈ Y → p x = r x) :
    fluctStep L γ (kids L (nb Z)) v K p Y = fluctStep L γ (kids L (nb Y)) w H r Y := by
  have hy' : ∀ y ∈ Y, y.lev = 0+1 := fun y h => hz y (hy h)
  unfold fluctStep
  rw [Reindex.restrict_fluct _ _ _ _ (kids L (nb Y)) _ _ _ _ Y (fun i hi => by
    rw [mem_kids ho (nb_lev hz),mem_kids ho (nb_lev hy')]
    exact iff_of_true (self_nb _ (hy hi)) (self_nb _ hi))]
  unfold 𝒮 Extraction.act
  refine sum_congr rfl fun C hc => ?_
  have hs := (mem_filter.mp hc).2
  have h₁ : (∏ W ∈ C.toLeft, K W) = ∏ W ∈ C.toLeft, H W := by
    refine prod_congr rfl fun W hw => hk W fun x hx => ?_
    rw [← hs]
    exact mem_supp_cl (mem_union_left _ (Polymer.mem_U.mpr ⟨W,hw,hx⟩))
  have h₂ : (∏ i ∈ C.toRight, p i) = ∏ i ∈ C.toRight, r i := by
    refine prod_congr rfl fun i hi => hp i ?_
    rw [← hs]
    exact mem_supp_cl (mem_union_right _ hi)
  rw [wgt,wgt,h₁,h₂,hs]
  split
  · exact congrArg (_ * ·) (prod_congr rfl fun x hx => hv _ (mem_filter.mp (mem_sdiff.mp hx).1).2)
  rfl

lemma extract_local
    {v w : Blk → ℂ} {K J : Finset Blk → ℂ} (F : Finset Blk → Blk → ℂ) (E : Blk → ℂ)
    (hv : ∀ x ∈ Z, v x = w x) (hk : ∀ Y ⊆ Z, K Y = J Y) :
    extractStep L (nb Z) v K F E Z = extractStep L (nb Z) w J F E Z := by
  unfold extractStep
  rw [Reindex.restrict_extract (self_nb _),Reindex.restrict_extract (self_nb _)]
  exact congrArg (_ * ·) (Reindex.extract_congr hv (fun i hi => by rw [newW,newW,hv i hi])
    hk (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl))

lemma blocked_fibre (ho : Odd L) (hz : ∀ z ∈ Z, z.lev = 0+1)
    {x : Blk} (hx : x ∈ Z) (v : Blk → ℂ) :
    blockedWeight L (kids L (nb Z)) v x = ∏ y ∈ kids L {x}, v y := by
  refine prod_congr ?_ fun _ _ => rfl
  ext y
  rw [mem_filter,mem_kids ho (nb_lev hz),Bulk.kids_one ho (hz x hx)]
  exact and_iff_right_of_imp fun he => he.symm ▸ self_nb _ hx

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε} {n : ℕ} {k w : Family A} {y : Blk}

lemma weight_zero (A : D.Dynamics P ε) (ζ : Sm) : weight A 0 ζ = 1 := by
  rw [weight_normalized]
  have hz : FluctuationLaw.smearSource 0 = 0 := by ext; simp [FluctuationLaw.smearSource]
  simp [normalized,hz,ProbabilityTheory.variance,ProbabilityTheory.evariance]

def lineV (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : Blk) :=
  Complex.exp (-potential Set.univ (A.input g m n).g (A.input g m n).m (ctAt P.L ε A.J.D.cov)
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {x} (down P.L ε φ)))

lemma lineV_blocked (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm)
    (hz : ∀ z ∈ Z, z.lev = 0+1) {x} (hx : x ∈ Z) :
    blockedWeight P.L (kids P.L (nb Z)) (lineV A g m n φ) x =
    Complex.exp (-coarsePotential P.L ε A.J.D.cov (A.input g m n).g (A.input g m n).m
      (restrictSmooth A.S.rg.σ A.S.rg.hσ {x} φ)) := by
  rw [blocked_fibre P.odd hz hx,← quartic_eq,← massTerm_eq,
    ← fibre_potential P.odd (hz x hx),← sum_neg_distrib,Complex.exp_sum,quartic_eq,massTerm_eq]
  rfl

variable (T : StepLine A.J.M P.odd (A.input g m n) k w y)
    (hk : values k = A.bulkInput g m n) (z : ℂ) (φ : Sm)

include T hk in
theorem line_fluct (hz : IsPoly P.L 1 Z) (hy : Y ⊆ Z)
    (hw : SupportedOnPolymers P.L 0 (values w)) (h : A.Critical g m) :
    fluctStep P.L A.J.M.P (kids P.L (nb Z)) (lineV A g m n φ)
      (fineCorner A g m n φ 0 (values w) 0 z 0) (fineP A g m n φ) Y =
    T.J z Y (restrictSmooth A.S.rg.σ A.S.rg.hσ Y φ) := by
  have hu := stepInputK_supported (A.J.D.C:E3 → ℝ) (u := A.input g m n) (h.adm n).support
  by_cases hp : IsPoly P.L 1 Y
  swap
  · have hn : ¬ Cluster.Conn (Tch P.L) Y := fun hc => hp ⟨hc,fun x hx => hz.2 x (hy hx)⟩
    refine Eq.trans ?_ (T.support z Y hp _).symm
    apply reblock_conn (q := up (L := P.L)) (fun x y h => tch_mono (sub_up P.odd x)
      (sub_up P.odd y) h) (by simp) _ hn
    intro X hx
    have hnp : ¬ IsPoly P.L 0 X := fun hh => hx hh.1
    funext ζ
    simp only [fineCorner,evalData,show A.bulkInput g m n X = fun _ => 0 from funext (hu X hnp),
      show values w X = fun _ => 0 from funext (hw X hnp),mul_zero,add_zero,Pi.zero_apply]
  have he := congrFun (congrFun (T.formula z) Y) (restrictSmooth A.S.rg.σ A.S.rg.hσ Y φ)
  refine Eq.trans ?_ he.symm
  simp only [fluctuationFor]
  erw [if_pos hp]
  refine fluct_local P.odd hz.2 hy A.J.M.P ?_ ?_ ?_
  · intro x hx
    erw [dif_pos hx,shrinkField_restrictSmooth]; rfl
  · intro X hX
    funext ζ
    erw [dif_pos hX,shrinkField_restrictSmooth]
    simp only [fineCorner,weight_zero,mul_one,zero_mul,add_zero,evalData,← hk,values,down,
      Activity.shift,perturb,Activity.add,Activity.smul,smul_eq_mul,map_add,
      add_comm (restrictSmooth _ _ _ ζ)]
    rfl
  · intro x hx
    funext ζ
    have hlev : x.lev = 0 := Nat.succ.inj (hp.2 _ hx)
    erw [dif_pos hx,T.localP x hlev,shrinkField_restrictSmooth]
    unfold fineP ordinaryP
    rw [quartic_eq,massTerm_eq,ctAt,wick_next]
    rw [wick_eq]; rfl

include T hk

theorem line_corner (hw : SupportedOnPolymers P.L 0 (values w)) (h : A.Critical g m)
    (Z : Finset Blk) :
    evalData A (corner A g m n 0 (values w) 0 z 0) Z φ = evalData A (T.output z) Z φ := by
  by_cases hz : IsPoly P.L 1 Z
  swap
  · have hz' : ¬ IsPoly A.S.rg.L 1 Z := hz
    simp only [evalData,corner,if_neg hz,StepLine.output,extractBackground,extractionFor,if_neg hz']
  let F := fun W l => localZero A g m n W l + localField A g m n φ W l
  let E := fun l => ∑ W ∈ sm P.L l, localZero A g m n W l
  let v := lineV A g m n φ
  let K := fineCorner A g m n φ 0 (values w) 0 z 0
  let p := fineP A g m n φ
  have he : evalData A (corner A g m n 0 (values w) 0 z 0) Z φ =
      BMS.finiteStep P.L A.J.M.P (nb Z) v K p F E Z := by
    symm
    simp only [evalData,corner,if_pos hz]
    refine finiteStep_congr P.odd hz.2 ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rw [dif_pos hx,shrinkField_restrictSmooth]; rfl
    · intro Y hy
      funext ζ
      rw [dif_pos hy,shrinkField_restrictSmooth]
      simp only [K,zero_mul,fineCorner,evalData,map_add,down,add_comm (restrictSmooth _ _ _ ζ)]
    · intro x hx
      funext ζ
      rw [dif_pos hx,shrinkField_restrictSmooth]
      unfold p fineP ordinaryP
      rw [quartic_eq,massTerm_eq,ctAt,wick_next]
      have h₀ : (A.J.D.C:E3 → ℝ) 0 = D.P (scalingDimension ε) 0 1 0 := wick_eq _
      rw [h₀]; rfl
    · intro l hl W _
      rw [dif_pos hl,restrictField_restrictSmooth]; rfl
  rw [he]
  unfold BMS.finiteStep
  dsimp only
  rw [image_kids P.odd (nb_lev hz.2)]
  let v' := blockedWeight P.L (kids P.L (nb Z)) v
  let J := fluctStep P.L A.J.M.P (kids P.L (nb Z)) v K p
  change extractStep P.L (nb Z) v' J F E Z = _
  simp only [evalData,StepLine.output,extractBackground,extractionFor]
  erw [if_pos hz]
  let F' := fun W l => if hl : l ∈ Z then localZero A g m n W l +
    stepF₁ P.L ε A.J.D.cov A.J.M.P (A.input g m n) W l
      (restrictField (singleton_subset_iff.mpr hl) (restrictSmooth A.S.rg.σ A.S.rg.hσ Z φ)) else 0
  have he' : extractStep P.L (nb Z) v' J F E Z = extractStep P.L (nb Z) v' J F' E Z := by
    unfold extractStep
    rw [Reindex.restrict_extract (self_nb _),Reindex.restrict_extract (self_nb _)]
    have hf (W l) (hl : l ∈ Z) : F W l = F' W l := by
      unfold F'; rw [dif_pos hl,restrictField_restrictSmooth]; rfl
    refine congrArg (_ * ·) (Reindex.extract_congr (S := (SmA P.L (nb Z)).filter (· ⊆ Z)) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
      (fun W hw l hl => congrArg Complex.exp (hf W l ((mem_filter.mp hw).2 hl)))
      (fun W hw l hl => congrArg Complex.exp (congrArg Neg.neg (hf W l ((mem_filter.mp hw).2 hl)))))
    intro l hl
    rw [newW,newW]
    exact congrArg (_ * ·) (prod_congr rfl fun W _ => congrArg Complex.exp (hf W l hl))
  rw [he']
  refine extract_local F' E ?_ ?_
  · intro x hx
    erw [dif_pos hx,restrictField_restrictSmooth]
    exact lineV_blocked A g m n φ hz.2 hx
  · intro Y hy
    rw [dif_pos hy,restrictField_restrictSmooth]
    exact line_fluct T hk z φ hz hy hw h

theorem oneMark_marked (hw : SupportedOnPolymers P.L 0 (values w)) (h : A.Critical g m)
    (Z : Finset Blk) :
    evalData A (oneMark A g m n 0 (values w)) Z φ = evalData A T.marked Z φ :=
  congrArg₂ (· - ·) (line_corner T hk 1 φ hw h Z) (line_corner T hk 0 φ hw h Z)

end
end ConformalPhi4.Volume
